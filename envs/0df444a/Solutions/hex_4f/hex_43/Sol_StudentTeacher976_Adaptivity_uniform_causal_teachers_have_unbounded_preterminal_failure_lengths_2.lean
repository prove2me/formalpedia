-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_preterminal_failure_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:30:54.071184+00:00
-- url     : https://prove2.me/submissions/4c16d3c2-f8d2-4256-8f18-85d0e5beb6c3

import Theorems.hex_60.hex_83.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_refutation_or_honesty_failure_lengths

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFP i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ N : ℕ,∃ x : Word,0<x.length ∧ N≤x.length ∧ ¬ Good x := by
  dsimp only
  intro N
  obtain ⟨x,hpos,hlarge,hbad⟩ := uniform_causal_teachers_have_unbounded_refutation_or_honesty_failure_lengths
    i P hhard r q hr hq f hf hshape hwin teacher hTeacher N
  refine ⟨x,hpos,hlarge,?_⟩
  intro hGood
  apply hbad
  constructor
  · intro t ht hn
    apply hGood.1 t ht
    exact fun s hs k hk => hn s hs.le k hk
  · exact hGood.2
end
