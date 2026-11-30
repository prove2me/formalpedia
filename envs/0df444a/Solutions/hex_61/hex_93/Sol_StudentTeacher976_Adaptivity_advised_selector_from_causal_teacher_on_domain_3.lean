-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.advised_selector_from_causal_teacher_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:35:21.308089+00:00
-- url     : https://prove2.me/submissions/de1e24bc-775f-4bfc-bc9c-4477e68d7b3c

import Theorems.hex_d4.hex_d4.Thm_StudentTeacher976_Adaptivity_advised_selector_from_preterminal_causal_teacher_on_domain

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length → (f x t (H x t)).length=resource q x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=resource q x.length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) →
    (∀ x∈domain,∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x∈domain,R x (S x) := by
  dsimp only
  intro hqueries hwidth hwin hhonest
  apply advised_selector_from_preterminal_causal_teacher_on_domain i P r q hr hq f hf
    teacher domain hTeacher
  · exact fun x hx t ht _ => hqueries x hx t ht
  · exact fun x hx t ht _ => hwidth x hx t ht
  · exact hwin
  · exact fun x hx t ht _ j hj => hhonest x hx t ht j hj
end
