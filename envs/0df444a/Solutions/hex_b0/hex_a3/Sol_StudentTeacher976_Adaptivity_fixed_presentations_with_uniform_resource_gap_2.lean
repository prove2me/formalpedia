-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.fixed_presentations_with_uniform_resource_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:27:53.431653+00:00
-- url     : https://prove2.me/submissions/023ec558-f0d5-4efa-be4e-6b6474826a13

import Theorems.hex_cd.hex_75.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_zero_and_growing_refutation_width
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y, s = tup [x,y] ∧ R x y} ∈ Delta i)
    (htotal : ∀ x, ∃ y, R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y, R x y → y.length ≤ b.eval x.length)
    (hhard : ¬ ∃ F : Word → Word, InFP i F ∧ ∀ x, R x (F x)) :
    ∃ P Q : RefutablePresentation i R,
      (∀ r q : ℕ → ℕ, PolyTimeLength r → PolyTimeLength q →
        ¬ ∃ f : Student, UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ g : Student, UniformStudent i g ∧ StudentShape Q (fun _ => 2) (fun _ => 1) g ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) g) ∧
      ∀ r q : ℕ → ℕ, AdmissibleRounds r → AdmissibleQueries q →
        ∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g := by
  obtain ⟨P,Q,_hzero,_hnonconstant,_hwidth,hP,hQ2,hQall⟩ :=
    fixed_presentations_with_zero_and_growing_refutation_width i R hR htotal b hbound hhard
  exact ⟨P,Q,hP,hQ2,hQall⟩
