%{

  open Lexing
  open Kawa

%}
%left OR
%left AND
%left EQUAL NOT_EQUAL STRUCT_EQUAL STRUCT_NOT_EQUAL
%left  LESS LESS_EQUAL GREATER GREATER_EQUAL INSTANCEOF
%left PLUS SUB
%left MUL DIV MOD
%right UMINUS NOT 
%left POINT
%token STRUCT_EQUAL STRUCT_NOT_EQUAL
%token LBRACKET RBRACKET
%token INSTANCEOF
%token FINAL
%token ABSTRACT
%token ASSIGN
%token COMMA
%token <int> INT
%token <string> IDENT
%token <bool> BOOL
%token MAIN
%token LPAR RPAR BEGIN END SEMI
%token PRINT
%token VAR ATTRIBUTE METHOD CLASS EXTENDS IF ELSE WHILE RETURN
(**types**)
%token  TINT
%token TBOOL
%token VOID
(**expression**)
%token PLUS
%token SUB
%token DIV
%token MOD
%token MUL
%token EQUAL
%token NOT_EQUAL
%token LESS
%token LESS_EQUAL
%token AND 
%token OR
%token THIS
%token NOT 
%token GREATER 
%token GREATER_EQUAL
(**variables**)
%token POINT
%token NEW 
%token EOF
%token SUPER
%token STATIC
%start program
%type <Kawa.program> program
%type <Kawa.expr> expression
%type <Kawa.instr> instruction
%type <Kawa.mem_access> mem
%type <Kawa.typ> Type
%type <(string * Kawa.typ * Kawa.expr option) list> var_decl
%type <Kawa.class_def> class_def
%type <bool * bool * string * Kawa.typ * Kawa.expr option> attr_decl
%type <(string * Kawa.typ) list> params
%type <Kawa.method_def> method_def
%type <string * Kawa.expr option> var_binding

%%
Type :
  | TINT { TInt }
  | TBOOL { TBool }
  | VOID { TVoid }
  | id=IDENT { TClass(id) }
  | t=Type LBRACKET RBRACKET { TArray t }

program:
| globals=list(var_decl)
  classes=list(class_def)
  MAIN BEGIN main=list(instruction) END EOF
    { { classes; globals = List.concat globals (*car cahque decalration produit une liste *); main } }
;

attr_decl:
| ATTRIBUTE t=Type d=var_binding SEMI
    { let (nom, init) = d in (false, false, nom, t, init) }
| ATTRIBUTE FINAL t=Type d=var_binding SEMI
    { let (nom, init) = d in (false, true, nom, t, init) }
| ATTRIBUTE STATIC t=Type d=var_binding SEMI
    { let (nom, init) = d in (true, false, nom, t, init) }
| ATTRIBUTE STATIC FINAL t=Type d=var_binding SEMI
    { let (nom, init) = d in (true, true, nom, t, init) }
;
class_def:
| CLASS name=IDENT
  BEGIN attributes=list(attr_decl) methods=list(method_def) END
    { { class_name=name; attributes; methods; parent=None ; is_abstract=false } }   (*cas ou pas dheritage *)

| CLASS name=IDENT EXTENDS parent=IDENT (*cas ou il ya de lheritage *)
  BEGIN attributes=list(attr_decl) methods=list(method_def) END
    { { class_name=name; attributes; methods; parent=Some parent ;  is_abstract=false } }
| ABSTRACT CLASS name=IDENT
  BEGIN attributes=list(attr_decl) methods=list(method_def) END
    { { class_name=name; attributes; methods; parent=None; is_abstract=true } }

| ABSTRACT CLASS name=IDENT EXTENDS parent=IDENT
  BEGIN attributes=list(attr_decl) methods=list(method_def) END
    { { class_name=name; attributes; methods; parent=Some parent; is_abstract=true } }
;
params:
| { [] }
| t=Type id=IDENT { [(id, t)] }
| t=Type id=IDENT COMMA rest=params { (id, t) :: rest }
;
method_def:
| METHOD t=Type name=IDENT LPAR params=params RPAR
  BEGIN locals=list(var_decl) code=list(instruction) END
    { { method_name=name; code; params; locals =List.concat locals; return=t ; is_abstract=false} }
| ABSTRACT METHOD t=Type name=IDENT LPAR params=params RPAR SEMI
    { { method_name=name; code=[]; params; locals=[]; return=t;
        is_abstract=true } }
;
instruction:
| PRINT LPAR e=expression RPAR SEMI
    { Print(e) }
| m=mem ASSIGN e=expression SEMI
    { Set(m, e) }
| IF LPAR cond=expression RPAR
  BEGIN yes=list(instruction) END
  ELSE BEGIN no=list(instruction) END
    { If(cond, yes, no) }
| WHILE LPAR cond=expression RPAR
  BEGIN body=list(instruction) END
    { While(cond, body) }
| RETURN e=expression SEMI
    { Return(e) }
| e=expression SEMI
    { Expr(e) }

;
expression:
| n=INT { Int(n) }
|b=BOOL { Bool(b) }
|THIS{This}
|m= mem {Get(m)}
| SUB e=expression %prec UMINUS { Unop(Opp, e) }
| NOT e=expression { Unop(Not, e) }
| e1=expression PLUS e2=expression { Binop(Add, e1, e2) }
| e1=expression SUB e2=expression { Binop(Sub, e1, e2) }
| e1=expression MUL e2=expression { Binop(Mul, e1, e2) }
| e1=expression DIV e2=expression { Binop(Div, e1, e2) }
| e1=expression MOD e2=expression { Binop(Rem, e1, e2) }
| e1=expression EQUAL e2=expression { Binop(Eq, e1, e2) }
| e1=expression NOT_EQUAL e2=expression { Binop(Neq, e1, e2) }
| e1=expression LESS e2=expression { Binop(Lt, e1, e2) }
| e1=expression LESS_EQUAL e2=expression { Binop(Le, e1, e2) }
| e1=expression GREATER e2=expression { Binop(Gt, e1, e2) }
| e1=expression GREATER_EQUAL e2=expression { Binop(Ge, e1, e2) }
| e1=expression AND e2=expression { Binop(And, e1, e2) }
| e1=expression OR e2=expression { Binop(Or, e1, e2) }
|SUPER POINT name=IDENT LPAR args=separated_list(COMMA, expression) RPAR
    { SuperMethCall (name, args, ref None) }
|LPAR e=expression RPAR {e}
|NEW i=IDENT{New(i)}
| NEW  id=IDENT LPAR args=separated_list(COMMA, expression) RPAR  { NewCstr(id, args) }
|e=expression POINT x=IDENT LPAR args=separated_list(COMMA, expression) RPAR { MethCall (e, x, args, ref None) }
| e=expression INSTANCEOF class_name=IDENT { Instanceof (e, class_name) }
| NEW t=Type LBRACKET size=expression RBRACKET
    { NewArray (t, size) }
| e1=expression STRUCT_EQUAL e2=expression
    { Binop (StructEq, e1, e2) }
| e1=expression STRUCT_NOT_EQUAL e2=expression
    { Binop (StructNeq, e1, e2) }
;
mem:
|x=IDENT{Var(x)}
|e=expression POINT x2=IDENT {Field(e,x2)}
| m=mem LBRACKET i=expression RBRACKET { Index (Get m, i) }
;

var_decl:
| VAR t=Type bindings=separated_nonempty_list(COMMA, var_binding) SEMI
    { List.map (fun (id, init) -> (id, t, init)) bindings }
;

var_binding: (*le sinitialisation ou pas *)
| id=IDENT { (id, None) }
| id=IDENT ASSIGN e=expression { (id, Some e) }
;