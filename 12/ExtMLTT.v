(*Extenzinális Martin-Löf Type Theory*)

Class ExtensionalMartinLofTypeTheory := mk_ExtensionalMartinLofTypeTheory {
 
  (*Objektumok*)
 
  Ty : Type; 
  
  Tm : Ty -> Type;

  Pi : forall (A : Ty), (Tm A -> Ty) -> Ty;

  Id : forall (A : Ty) (x y : Tm A), Ty;
  
  (*Operációk*)

  lam : forall A (B : Tm A -> Ty),
    (forall (x : Tm A), Tm (B x)) -> Tm (Pi A B);
  app : forall A (B : Tm A -> Ty),
    Tm (Pi A B) -> forall (x : Tm A), Tm (B x);

  refl : forall A (x y : Tm A), 
    x = y -> Tm (Id A x y);
  
  equality_reflection : forall A (x y : Tm A), 
    Tm (Id A x y) -> x = y;
    
  (*Egyenlőségek*)

  beta_Pi : forall A B f,
    app A B (lam A B f) = f;

  eta_Pi : forall A B t,
    lam A B (app A B t) = t;

  beta_Id : forall A (x y : Tm A) t, 
    refl A x y (equality_reflection A x y t) = t;

  eta_Id : forall A (x y : Tm A) p, 
    equality_reflection A x y (refl A x y p) = p}.

Context {emltt : ExtensionalMartinLofTypeTheory}.

(*Lehet benne LOGIKÁT csinálni*)

Notation "A → B" := (Pi A (fun _ => B)) (at level 40, no associativity) : type_scope.

Lemma I_combinator : forall (A : Ty), Tm (A → A).
Proof.
intros.
apply lam.
auto.
Defined.

(* 
 A → (B → A) = 
 Pi A (fun _ => 
    Pi B (fun _ =>
      A)) 
*)

Lemma K_combi : forall (A B : Ty), Tm (A → (B → A)).
Proof.
intros.
apply lam.
intros.
apply lam.
intros.
auto.
Defined. 

Lemma I_combinator_v : forall (A : Ty), Tm ((A → A) → (A → A)).
Proof.
intros.
apply lam.
intros.
exact x.
Show Proof.
Defined. 

(*Kvantorok és egyenlőség*)

Lemma sym_1 (A : Ty) (x y : Tm A) : Tm (Id A x y) -> Tm (Id A y x).
Proof.
  intros p.
  assert (H : x = y).
  apply equality_reflection.
  exact p.
  subst y.
  exact p.
Defined.

(*

"minden x : A-ra B(x)" fordítása:

Pi A (fun x => B x) 

tehát amikor lekötjük x-et, akkor azt egy fun köti le.

"minden x y : A-ra x = y -> y = x" tehát

Pi A (fun x =>
    Pi A (fun y =>
      Pi (Id A x y) (fun _ => Id A y x)
    )
*)

Definition sym_type (A : Ty) : Ty :=
  Pi A (fun x =>
    Pi A (fun y =>
      Pi (Id A x y) (fun _ => Id A y x)
    )
  ).


Lemma sym_2 (A : Ty) : Tm (sym_type A).
Proof. 
  unfold sym_type.
  apply lam.
  intros.
  apply lam.
  intros.
  apply lam.
  intros H.
  apply sym_1.
  exact H.
Defined.


Class ExtensionalMartinLofTypeTheoryWithAnd := {
  
  And : Ty -> Ty -> Ty;

  and_pair : forall A B,
    Tm A -> Tm B -> Tm (And A B);

  and_fst : forall A B,
    Tm (And A B) -> Tm A;

  and_snd : forall A B,
    Tm (And A B) -> Tm B;

  beta_And_fst : forall A B a b,
    and_fst A B (and_pair A B a b) = a;

  beta_And_snd : forall A B a b,
    and_snd A B (and_pair A B a b) = b;

  eta_And : forall A B p,
    and_pair A B (and_fst A B p) (and_snd A B p) = p
}.


Context {W : ExtensionalMartinLofTypeTheoryWithAnd}.

Lemma curry (A B C : Ty) :
  Tm (((And A B) → C) → (A → (B → C))).
Proof.
  apply lam.
  intros f.
  apply lam.
  intros a.
  apply lam.
  intros b.
  apply app in f.
  exact f.
  apply and_pair.
  all: auto.
Qed.

