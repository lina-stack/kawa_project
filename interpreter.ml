open Kawa

type value =
  | VInt  of int
  | VBool of bool
  | VObj  of obj
  | VArray of array_obj
  | Null
and array_obj = {
  element_type: typ;
  elements: value array;
}
and obj = {
  cls:    string;
  fields: (string, value) Hashtbl.t;
}

exception Error of string
exception Return of value

let exec_prog (p: program): unit =
  let env_static = Hashtbl.create 16 in
List.iter(fun c ->
    let champs = Hashtbl.create 8 in
    List.iter
      (fun (est_static, _, nom, _, _) ->
        if est_static then Hashtbl.replace champs nom Null)
      c.attributes;
    Hashtbl.add env_static c.class_name champs) (*environemetn des champs statics par calsses  cle = calss name valeu rces un tebleau de champs *)
  p.classes;
  let env = Hashtbl.create 16 in
  let envc = Hashtbl.create 16 in
  List.iter (fun (nom, _, _) -> Hashtbl.add env nom Null) p.globals;
  List.iter (fun c -> Hashtbl.add envc c.class_name c) p.classes;
let instruction_initialisation cible initialiseur =
  match initialiseur with
  | None -> []
  | Some expression -> [Set (cible, expression)]
in 

 let rec eval_call owner_class f this args =
  let lenv = Hashtbl.copy env in
  Hashtbl.add lenv "this" this;
  List.iter2 (fun (name, _) value ->Hashtbl.replace lenv name value)f.params args;
  List.iter (fun (name, _ , _) -> Hashtbl.replace lenv name Null)f.locals;
  let initialisations_locales =
    List.concat
      (List.map
         (fun (nom, _, initialiseur) ->
           instruction_initialisation (Var nom) initialiseur)
         f.locals)
  in
  try
    exec_seq (initialisations_locales @ f.code) lenv (Some owner_class);
    Null
  with
  | Return value -> value
   
  and compatible v t = match v, t with
  | VInt _, TInt -> true
  | VBool _, TBool -> true
  | VObj o, TClass expected -> is_subclass o.cls expected
  | Null, TClass _ -> true
  | _ -> false

and is_subclass actual expected =(*sous typage *)
  if actual = expected then true
  else
    let c = Hashtbl.find envc actual in
    match c.parent with
    | Some parent -> is_subclass parent expected
    | None -> false

  and find_constructor cname args =
  let c = Hashtbl.find envc cname in
  try
    List.find (fun m ->
        m.method_name = "constructor"
        && List.length m.params = List.length args
        && List.for_all2 (fun (_, t) v -> compatible v t) m.params args)
      c.methods
  with Not_found -> raise (Error ("no constructor for " ^ cname))

  and find_method cname mname args =
  let c = Hashtbl.find envc cname in
  try
    let m =
      List.find (fun m ->
        m.method_name = mname
        && List.length m.params = List.length args
        &&   List.map snd m.params = args)
        c.methods
        
    in
    (cname, m)
  with Not_found ->
    match c.parent with
    | Some parent -> find_method parent mname args
    | None -> raise (Error ("no method " ^ mname))

  
 and all_attributes class_name =
  let c = Hashtbl.find envc class_name in
  let parent_attributes =
    match c.parent with
    | Some parent -> all_attributes parent
    | None -> []
  in
  let instance_attributes =
    List.filter
      (fun (est_static, _, _, _, _) -> not est_static)
      c.attributes
  in
  parent_attributes @ instance_attributes

and find_static_owner class_name attribute_name =
  let c = Hashtbl.find envc class_name in
  try
    let (est_static, _, _, _, _) =
      List.find
        (fun (_, _, nom, _, _) -> nom = attribute_name)
        c.attributes
    in
    if est_static then class_name
    else raise (Error ("cet attribut n'est pas static"))
  with Not_found ->
    match c.parent with
    | Some parent -> find_static_owner parent attribute_name
    | None -> raise (Error ("attribut static inexistant : " ^ attribute_name))
    (*recherche dun atribut static *)
  and exec_seq s lenv current_class =
    let rec evali e = match eval e with
      | VInt n -> n
      | _ -> assert false
    and evalb e = match eval e with
      | VBool b -> b
      | _ -> assert false
    and evalo e = match eval e with
      | VObj o -> o
      | _ -> assert false
        
    and eval (e : expr) : value = match e with
  | Int n -> VInt n
  | Bool b -> VBool b
  | Unop (op, e1) ->
      begin match op with
      | Opp -> VInt (- (evali e1))
      | Not -> VBool (not (evalb e1))
      end
  | Binop (op, e1, e2) ->
  (*********************************)
  (*fonction helper pour cmparer legaliet structurell au lieu de legalite des poineur *)
  let rec structural_equal v1 v2 =
  match v1, v2 with
  | VInt a, VInt b -> a = b
  | VBool a, VBool b -> a = b
  | Null, Null -> true
  | VObj o1, VObj o2 ->
      o1.cls = o2.cls
      && List.for_all
           (fun (_, _, name, _, _) ->
             structural_equal
               (Hashtbl.find o1.fields name)
               (Hashtbl.find o2.fields name))
           (all_attributes o1.cls)
  | _ -> false 
           in 
      (*********************************************)
      let int_op f = VInt (f (evali e1) (evali e2)) in
      let cmp_op f = VBool (f (evali e1) (evali e2)) in
      let eq_val v1 v2 = match v1, v2 with
      | VObj o1, VObj o2 -> o1 == o2
      | _ -> v1 = v2 in 
      begin match op with
      | Add -> int_op ( + )
      | Sub -> int_op ( - )
      | Mul -> int_op ( * )
      | Div -> int_op ( / )
      | Rem -> int_op ( mod )
      | Lt  -> cmp_op ( < )
      | Le  -> cmp_op ( <= )
      | And -> VBool (evalb e1 && evalb e2)
      | Or  -> VBool (evalb e1 || evalb e2)
      | Eq  -> VBool (eq_val (eval e1) (eval e2))
      | Neq -> VBool (not (eq_val (eval e1) (eval e2)))
      | StructEq ->
    VBool (structural_equal (eval e1) (eval e2))
| StructNeq ->
    VBool (not (structural_equal (eval e1) (eval e2)))
      end
      
  | Get m ->
   begin  match m with
    | Var s -> Hashtbl.find  lenv s 
    | Field (Get (Var class_name), nom) (* dasn le cas sun acces static class  champ *)
    when not (Hashtbl.mem lenv class_name)
      && Hashtbl.mem envc class_name ->
    let owner = find_static_owner class_name nom in
    Hashtbl.find (Hashtbl.find env_static owner) nom

   | Field (e, s) ->
    let o = evalo e in
    Hashtbl.find o.fields s
    
   | Index (array_expr, index_expr) ->
    let array_value = eval array_expr in
    let index = evali index_expr in
    begin match array_value with
    | VArray tableau ->
        if index < 0 || index >= Array.length tableau.elements then
          raise (Error "indice de tableau hors limites");
        tableau.elements.(index)
    | _ -> raise (Error "indexation d'une valeur qui n'est pas un tableau")
    end
    | _ -> failwith "case not implemented in type_mem_access"

   end 

  | This ->
       Hashtbl.find lenv "this"
 | New cls_name ->
    let fields = Hashtbl.create 16 in
    List.iter
      (fun (_,_, nom, _, _) -> Hashtbl.add fields nom Null)
      (all_attributes cls_name);

    let objet = VObj { cls = cls_name; fields } in

    let ancien_this =
      try Some (Hashtbl.find lenv "this")
      with Not_found -> None
    in
    let restaurer_this () =
      match ancien_this with
      | Some valeur -> Hashtbl.replace lenv "this" valeur
      | None -> Hashtbl.remove lenv "this"
    in

    Hashtbl.replace lenv "this" objet;
    begin
      try
        List.iter
          (fun (_,_, nom, _, initialiseur) ->
            match initialiseur with
            | None -> ()
            | Some expression ->
                Hashtbl.replace fields nom (eval expression))
          (all_attributes cls_name);
        restaurer_this ();
        objet
      with exn ->
        restaurer_this ();
        raise exn
    end

  | NewCstr (cls_name, args) ->
    let fields = Hashtbl.create 16 in
     let ancien_this =
      try Some (Hashtbl.find lenv "this")
      with Not_found -> None
    in
    let restaurer_this () =
      match ancien_this with
      | Some valeur -> Hashtbl.replace lenv "this" valeur
      | None -> Hashtbl.remove lenv "this"
    in
    List.iter (fun (_,_,x, _,_) -> Hashtbl.add fields x Null)  (all_attributes cls_name);
    let o = VObj { cls = cls_name; fields } in
    let vargs = List.map eval  args in       (*evaluer les expressions en argument *)
    let m = find_constructor cls_name vargs in 
      Hashtbl.replace lenv "this" o;
     begin
      try
    List.iter (fun (_,_, nom, _, initialiseur) ->
   match initialiseur with
  | None -> ()
  | Some expression ->
      Hashtbl.replace fields nom (eval expression))
 (all_attributes cls_name);
  restaurer_this ()
      with exn ->
        restaurer_this ();
        raise exn
    end;  
    eval_call cls_name m o vargs;                
    o (*le constructeur ne renvoi rien donc l'apell ne suffit pas *)
(* example ou il fatu restuareer this (quand on fait new b on cahnge de class donc le this change donc je dois le restaurer apres )
class a {
  attribute int x = 10;

  method int lire() {
    var b autre;
    autre = new b;
    return this.x;
  }
}

class b {
  attribute int x = 99;
}

var a objet;

main {
  objet = new a;
  print(objet.lire());
}*)

| MethCall (obj_expr, meth_name, args, selected_params) ->
    begin match eval obj_expr with
    | VObj o ->
        let vargs = List.map eval args in
         let param_types =
          match !selected_params with
          | Some types -> types
          | None -> raise (Error "surcharge non resolue par le typechecker")
        in
        let owner_class, m = find_method o.cls meth_name param_types in
        eval_call owner_class m (VObj o) vargs
    | _ -> failwith "not a class"
    end
 
| SuperMethCall (meth_name, args, selected_params) ->
    begin match current_class with
    | None ->
        raise (Error "super utilisé hors d'une méthode")
    | Some class_name ->
        let current_class_def = Hashtbl.find envc class_name in
        begin match current_class_def.parent with
        | None ->
            raise (Error "super utilisé dans une classe sans parent")
        | Some parent_name ->
            let this = Hashtbl.find lenv "this" in
            let vargs = List.map eval args in
             let param_types =
          match !selected_params with
          | Some types -> types
          | None -> raise (Error "surcharge non resolue par le typechecker")
        in
        let owner_class, m = find_method parent_name meth_name param_types in
            eval_call owner_class m this vargs
        end

    end
    | Instanceof (e, class_name) ->
    begin match eval e with
    | VObj objet -> VBool (is_subclass objet.cls class_name)
    | _ -> VBool false
    end
    | NewArray (element_type, size_expr) ->
    let size = evali size_expr in
    if size < 0 then
      raise (Error "taille de tableau negative")
    else
      VArray {
        element_type;
        elements = Array.make size Null;
      }
     | _ -> failwith "case not implemented in eval"

    in
  
    let rec exec (i: instr): unit = match i with
      | Print e -> Printf.printf "%d\n" (evali e)

      | Set (m, e) ->
    let value = eval e in
    begin match m with
    | Var name ->
        Hashtbl.replace lenv name value

   | Field (Get (Var class_name), nom)
    when not (Hashtbl.mem lenv class_name)
      && Hashtbl.mem envc class_name ->
    let owner = find_static_owner class_name nom in
    Hashtbl.replace (Hashtbl.find env_static owner) nom value

| Field (obj_expr, nom) ->
    let objet = evalo obj_expr in
    Hashtbl.replace objet.fields nom value 
| Index (array_expr, index_expr) ->
    let array_value = eval array_expr in
    let index = evali index_expr in
    begin match array_value with
    | VArray tableau ->
        if index < 0 || index >= Array.length tableau.elements then
          raise (Error "indice de tableau hors limites");
        if not (compatible value tableau.element_type) then
          raise (Error "type incompatible avec le type reel du tableau");
        tableau.elements.(index) <- value
    | _ -> raise (Error "indexation d'une valeur qui n'est pas un tableau")
    end
end (*praeil champ static ou pas *)
     | If (cond, yes, no) ->
    if evalb cond then
      exec_seq yes
    else
      exec_seq no

| While (cond, body) ->
    while evalb cond do
      exec_seq body
    done
   | Expr e ->
    let _ = eval e in
    ()
  | Return e -> raise (Return (eval e))
| _ -> failwith "case not implemented in exec"

    and exec_seq s = 
      List.iter exec s
in
    exec_seq s
in
 let initialisations_globales = List.concat (List.map (fun (nom, _, initialiseur) -> instruction_initialisation (Var nom) initialiseur)
       p.globals)
in
let initialisations_statiques =
  List.concat
    (List.map
       (fun c ->
         List.fold_right
           (fun (est_static, _, nom, _, initialiseur) suite ->
             match est_static, initialiseur with
             | true, Some expression ->
                 Set (Field (Get (Var c.class_name), nom), expression) :: suite
             | _ -> suite)
           c.attributes
           [])
       p.classes)
in
exec_seq initialisations_globales env None;
exec_seq initialisations_statiques env None;
exec_seq p.main env None
(*example sur pourquoi il faut aussi retrurner la class owner dans find methode class A {
  method void constructor() {}

  method int g() {
    return 1;
  }
}

class B extends A {
  method void constructor() {}

  method int g() {
    return 2;
  }

  method int f() {
    return super.g();
  }
}

class C extends B {
  method void constructor() {}
}

main {
  var C objet;
  objet = new C();
  print(objet.f());
}*)