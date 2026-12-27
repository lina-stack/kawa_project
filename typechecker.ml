open Kawa
exception Error of string
let error s = raise (Error s)

let type_error ty_actual ty_expected =
  error (Printf.sprintf "expected %s, got %s"
           (typ_to_string ty_expected) (typ_to_string ty_actual))

module Env = Map.Make(String)
type tenv = typ Env.t
type cenv = typ Env.t
let add_env l tenv =
  List.fold_left (fun env (x, t) -> Env.add x t env) tenv l
let add_env2 l tenv =
  List.fold_left (fun env t -> Env.add t.class_name t env) tenv l

  let typecheck_prog p =
    let global_types =
  List.map (fun (name, typ, _) -> (name, typ)) p.globals
in
let tenv = add_env global_types Env.empty in
  let cenv = add_env2 p.classes Env.empty in
   let rec find_attribute class_name attribute_name =
    let c = Env.find class_name cenv in
    try
      let (est_static, est_final, _, typ, _) =
        List.find
          (fun (_, _, nom, _, _) -> nom = attribute_name)
          c.attributes
      in
      (est_static, est_final, Some class_name, typ)
    with Not_found ->
      match c.parent with
      | Some parent -> find_attribute parent attribute_name
      | None -> error ("attribut inexistant : " ^ attribute_name)
    in 
  let rec verify_fils c1 c2 = 
    match c1 , c2  with 
    |TInt , TInt -> true 
    |TBool , TBool -> true 
    | TVoid ,  TVoid -> true 
    | TArray t1, TArray t2 -> verify_fils t1 t2
    | TClass s1 , TClass s2  ->  
      begin 
      let t1=Env.find s1 cenv in
    let t2 = Env.find s2 cenv in  
  match t1.parent with 
  | None -> if t1.class_name =t2.class_name   then 
    true 
else false 
 | Some pname -> 
  if t1.class_name =t2.class_name  then 
    true 
else verify_fils (TClass pname) c2 
end 
|_  , _ -> false in 

let rec verify_fils_list  l1 l2 =
  match l1, l2 with
  | [], [] -> true
  | x :: xs, y :: ys ->
      verify_fils  x y && verify_fils_list  xs ys
  | _, _ -> false in 

  let rec check e typ tenv =
    let typ_e = type_expr e tenv in

    if typ_e <> typ then type_error typ_e typ

  and type_expr e tenv = match e with
    | Int _  -> TInt
    |Bool b -> TBool
    | This ->
    (try
      Env.find "this" tenv
    with
    | Not_found -> error "erreur de typage sur this ")
    | Get m ->
    let (_,_, _, typ) = type_mem_access m tenv in
    typ
   | Unop (u, e) ->
    begin match u with
    | Opp ->
        check e TInt tenv;
        TInt
    | Not ->
        check e TBool tenv;
        TBool
    end
    
    | Binop (b, e1, e2) ->
    let t1 = type_expr e1 tenv in
    let t2 = type_expr e2 tenv in
    begin match b with
    | Add | Sub | Mul | Div | Rem ->
        check e1 TInt tenv;
        check e2 TInt tenv;
        TInt

    | Lt | Le | Gt | Ge ->
        check e1 TInt tenv;
        check e2 TInt tenv;
        TBool

    | Eq | Neq | StructEq | StructNeq ->
        if t1 = t2 then TBool
        else type_error t2 t1
    | And | Or ->
        check e1 TBool tenv;
        check e2 TBool tenv;
        TBool
    end

    |New s -> (* refuse de creer une classe abstraite *)
      (try
     let c = Env.find s cenv in
if c.is_abstract then
  error ("impossible de creer une instance de la classe abstraite " ^ s);
TClass c.class_name
    with
    | Not_found -> error "erreur de typage sur NEW C ")
   | NewCstr (s, l) ->
    (try 
    let class_def = Env.find s cenv in
        if class_def.is_abstract then
         error ("impossible de creer une instance de la classe abstraite " ^ s);

     let l1 =List.filter(fun m -> m.method_name = "constructor" && m.return = TVoid) class_def.methods in
      let l2= List.map (fun m -> List.map (fun(a,b)->b) m.params) l1 in
    let l3 = List.map(fun e  -> type_expr e tenv ) l in 
    
     if List.exists (fun params -> verify_fils_list l3 params) l2 then
         TClass s
     else
    error"erreru typage Constructeur "
    
   
  with 
  |Not_found -> error"class non existante" )
  |MethCall (e,ss,l,selected_params) ->  begin 
     let c= type_expr e tenv in 
     match c with 
     |TClass s -> 
      let class_def = Env.find s cenv in 
       let aux class_def s =
        let l1 =List.filter (fun m -> m.method_name = s) class_def.methods in
      let l2= List.map (fun m -> (List.map (fun(a,b)->b) m.params), m.return) l1 in
    let l3 = List.map(fun e  -> type_expr e tenv ) l in 
    let compatibles =List.filter(fun (params, _) -> verify_fils_list l3 params) l2 in

    let plus_precis p1 p2 = (*choisir le plus petit entre 2 calsses *)
  verify_fils_list p1 p2 && p1 <> p2 in

  let meilleures = (*je cherche la liste le fils el plus proche dans lheritage  *)
  List.filter(fun (p1, _) -> List.for_all(fun (p2, _) -> plus_precis p1 p2 || p1 = p2)compatibles)compatibles
    in  
   match meilleures with
|[(params, t)] ->selected_params := Some params;
                  t
| [] ->           
  begin match class_def.parent with
  | None -> error "methode introuvable"
  | Some v ->
    let parent_params = ref None in
    let result = type_expr (MethCall (New v, ss, l, parent_params)) tenv in
    selected_params := !parent_params;
    result
  end  
| _ -> error "ambiguite"
in 
aux class_def ss
end 

| SuperMethCall (method_name, args,selected_params) ->
    let this_type =
      try Env.find "this" tenv
      with Not_found -> error "super utilisé hors d'une méthode de classe"
    in
    begin match this_type with
    | TClass current_name ->
        let current_class = Env.find current_name cenv in
        begin match current_class.parent with
        | None -> error "super utilisé dans une classe sans parent"
        | Some parent_name ->
            let parent_params = ref None in
        let result =
          type_expr
            (MethCall (New parent_name, method_name, args, parent_params))
            tenv
        in
        selected_params := !parent_params;
        result
        end
    | _ -> error "type invalide pour this"
    end
| Instanceof (e, class_name) ->(*il faut verifier que la class est defini et que e est de type objet *)
    if not (Env.mem class_name cenv) then
      error ("classe inconnue : " ^ class_name);
    begin match type_expr e tenv with
    | TClass _ -> TBool
    | _ -> error "instanceof attend un objet"
    end
    | NewArray (element_type, size) ->
    check size TInt tenv;
    TArray element_type

  | _ -> failwith "case not implemented in type_expr"


  and type_mem_access m tenv =
     match m with
    | Var s -> begin
      let typ =
    try Env.find s tenv
    with Not_found -> error ("variable inconnue : " ^ s)
     in
      (false ,false, None, typ)
  end
    (* Classe.champ : accès statique *)
  | Field (Get (Var class_name), s)
        when not (Env.mem class_name tenv) && Env.mem class_name cenv ->
      let info = find_attribute class_name s in
      begin match info with
      | (true, _, _, _) -> info
      | _ -> error "cet attribut n'est pas static"
      end

  (* objet.champ : accès d'instance *)
  | Field (e, s) ->
      begin match type_expr e tenv with
      | TClass name ->
          let info = find_attribute name s in
          begin match info with
          | (false, _, _, _) -> info
          | _ -> error "un attribut static doit etre accede avec le nom de sa classe"
          end
      | _ -> error "l'expression avant le point n'est pas un objet"
        end
    
  | Index (array_expr, index_expr) ->
    check index_expr TInt tenv;
    begin match type_expr array_expr tenv with
    | TArray element_type -> (false, false, None, element_type)
    | _ -> error "l'indexation attend un tableau"
    end
  in
 let rec check_instr  current_method i ret tenv = match i with
    | Print e -> check e TInt tenv
   | Set (m, exp) ->
    let ( is_static , is_final, declaring_class, expected) = type_mem_access m tenv in
    let actual = type_expr exp tenv in
    if not (verify_fils actual expected) then
      type_error actual expected;
    if is_final then begin
       let current_class = 
        try
          match Env.find "this" tenv with
          | TClass name -> Some name
          | _ -> None
        with Not_found -> None
      in

      let assigns_this =
        match m with
        | Field (This, _) -> true(*  je peux modifier que les final qui sont a this  *)
        | _ -> false
      in
 (*ccurrentclaa et assing this permettent a eux deux de verifier qeu si je modifie un this mais que je suis dans la class courante qyand je le modifife  *)
      let allowed =
        current_method = Some "constructor"
        && current_class = declaring_class
        && assigns_this (*a linterierue du construciteru il est otorie a mdofier qe ucest attributs finaux
        pas ceux des autres class*)
      in

      if not allowed then
        error "un attribut final ne peut etre modifie que dans son constructeur"
    end

  (* example ou simplement verifier que cest un constructeur ne marche pas
  class a {
  attribute final int x;

  method void constructor() {
    this.x = 1;
  }
}

class b extends a {
  method void constructor() {
    this.x = 2;
  }
}

main {
}*)
   | If (exp, s1, s2) ->
    check exp TBool tenv;
    check_seq current_method s1 ret tenv;
    check_seq current_method s2 ret tenv
    | While (cond, body) ->
    check cond TBool tenv;
    check_seq current_method body ret tenv
    | Return e ->
       check e ret tenv
    | Expr e ->
      check e TVoid tenv
     
    | _ -> failwith "case not implemented in check_instr"
    
  and check_seq current_method s ret tenv =
  List.iter (fun i -> check_instr current_method i ret tenv) s
in
let rec always_returns = function (*si il ya un return tout le temps *)
  | [] -> false
  | Return _ :: _ -> true
  | If (_, yes, no) :: rest ->
      (always_returns yes && always_returns no)(*soit les deux en on soit personne na il est ailliuers soit il yen a un qui en a 
      et lautre il est aillieurs *)
      || always_returns rest
  | _ :: rest -> 
      always_returns rest
      (*cas particulier du while  
      il est possible davoir une boucle insatsfiable et le return est 
      a linterieure donc il sera jalas execute onc par precaution *)
in
let check_type = function
  | TClass name when not (Env.mem name cenv) ->
      error ("classe inconnue : " ^ name)
  | _ -> ()
in
let verifier_initialiseur type_att valeur_initiale env =
  check_type type_att;
  match valeur_initiale with
  | None -> ()
  | Some expression ->
      let type_reel = type_expr expression env in
      if not (verify_fils type_reel type_att) then
        type_error type_reel type_att
in
let check_mdef c m =
check_type m.return;
 let tenv_m = add_env m.params tenv in
  let tenv_m = Env.add "this" (TClass c.class_name) tenv_m in
let tenv_m =
  List.fold_left
    (fun env (nom, typ, initialiseur) ->
      verifier_initialiseur typ initialiseur env;
      Env.add nom typ env)
    tenv_m
    m.locals
    in 
List.iter (fun (_, typ) -> check_type typ) m.params;
List.iter (fun (_, typ , _) -> check_type typ) m.locals ;
 
  if not m.is_abstract then begin
  check_seq (Some m.method_name) m.code m.return tenv_m;
  if m.return <> TVoid && not (always_returns m.code) then
    error ("la methode " ^ m.method_name ^
           " ne retourne pas sur tous les chemins")
end
in

let rec all_methods class_name =
  let classe = Env.find class_name cenv in
  let inherited =
    match classe.parent with
    | Some parent -> all_methods parent
    | None -> []
  in
  let signature m =
    (m.method_name, List.map snd m.params, m.return)
  in
  let rec keep_first seen = function
    | [] -> []
    | m :: rest ->
        let key = signature m in
        if List.mem key seen then
          keep_first seen rest
        else
          m :: keep_first (key :: seen) rest
  in
  keep_first [] (classe.methods @ inherited)
in

let check_class c =
  begin match c.parent with
| Some parent -> check_type (TClass parent)
| None -> ()
end ;
let has_abstract_method =
  List.exists (fun (m : method_def) -> m.is_abstract) (all_methods c.class_name)
in
if has_abstract_method && not c.is_abstract then
  error ("la classe " ^ c.class_name ^
         " doit etre abstraite ou implementer ses methodes abstraites");
  let tenv_c = Env.add "this" (TClass c.class_name) tenv in

  List.iter
  (fun (est_static, est_final, _, typ, initialiseur) ->
    if est_static && est_final then begin(*cas satatic+final *)
      match initialiseur with
      | None -> error "un attribut static final doit avoir un initialiseur"
      | Some _ -> ()
    end;

    let env_initialiseur =
      if est_static then tenv else tenv_c (*pour ne pas autorise des ecriture comme this.x et x est static *)
    in
    verifier_initialiseur typ initialiseur env_initialiseur)
  c.attributes;
  
  List.iter (check_mdef c) c.methods
in
List.iter
  (fun (_, typ, initialiseur) ->
    verifier_initialiseur typ initialiseur tenv)
  p.globals;
List.iter check_class p.classes;
check_seq None p.main TVoid tenv