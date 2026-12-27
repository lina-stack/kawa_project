{

  open Lexing
  open Kawaparser

  exception Error of string
 let get_bool b = (b = "true")
  let keyword_or_ident =
  let h = Hashtbl.create 17 in
  List.iter (fun (s, k) -> Hashtbl.add h s k)
    [ "print",     PRINT;
        "main",      MAIN;
        "new",       NEW;
        "this",      THIS;
        "void",      VOID;
        "int",       TINT;
        "bool",      TBOOL;
        "var",       VAR;
        "attribute", ATTRIBUTE;
        "method",    METHOD;
        "class",     CLASS;
        "extends",   EXTENDS;
        "if",        IF;
        "else",      ELSE;
        "while",     WHILE;
        "super", SUPER;
        "final", FINAL;
        "static", STATIC ;
        "instanceof", INSTANCEOF;
        "abstract", ABSTRACT ;
        "return",    RETURN ];
  fun s ->
    try  Hashtbl.find h s
    with Not_found -> IDENT(s)
        
}
let boolean= "true" | "false"
let digit = ['0'-'9']
let number =  digit+
let alpha = ['a'-'z' 'A'-'Z']
let ident = ['a'-'z' 'A'-'Z' '_'] (alpha | '_' | digit)* (*mots commencant par une majuscule*)
  
rule token = parse
  | ['\n']            { new_line lexbuf; token lexbuf }
  | [' ' '\t' '\r']+  { token lexbuf }

  | "//" [^ '\n']* "\n"  { new_line lexbuf; token lexbuf }
  | "/*"                 { comment lexbuf; token lexbuf }
(**expression**)
 | number as n  { INT(int_of_string n) }
 |boolean as b {BOOL(get_bool b)}
 | ident as id  { keyword_or_ident id }
  |"+"   {PLUS}
  |"-"   {SUB}
  | "===" { STRUCT_EQUAL }
  | "=/=" { STRUCT_NOT_EQUAL }
  |"/"   {DIV}
  |"*"    {MUL}
  |"%"    {MOD}
  |"=="   {EQUAL}
  |"!="   {NOT_EQUAL}
  |"<"    {LESS}
  |"<="   {LESS_EQUAL}
  |"&&"   {AND}
  |"||"   {OR}
  |"!"   {NOT}
  |"."    {POINT}
  |">"  {GREATER}
  |">=" {GREATER_EQUAL}
  | "=" { ASSIGN }
  
  |"," { COMMA }
  | ";"  { SEMI }
  | "("  { LPAR }
  | ")"  { RPAR }
  | "{"  { BEGIN }
  | "}"  { END }

  | "[" { LBRACKET }
| "]" { RBRACKET }

  | _    { raise (Error ("unknown character : " ^ lexeme lexbuf)) }
  | eof  { EOF }

and comment = parse
  | "*/" { () }
  | _    { comment lexbuf }
  | eof  { raise (Error "unterminated comment") }
