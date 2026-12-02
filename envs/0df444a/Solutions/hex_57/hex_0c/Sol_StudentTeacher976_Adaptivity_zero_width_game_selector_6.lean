-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.zero_width_game_selector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:09:01.585381+00:00
-- url     : https://prove2.me/submissions/35bb75b1-f72f-4d0c-aecc-ab63f9d3a49b

import Theorems.hex_36.hex_22.Thm_StudentTeacher976_Adaptivity_uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hzero : P.refutationLength = 0)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) :
    ∃ F : Word → Word, InFP i F ∧ ∀ x, R x (F x) := by
  classical
  by_contra hhard
  have hnonconstant := (uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
    i P hhard r q hr hq f hf hshape hwin).1
  exact hnonconstant ⟨0,by rw [hzero,Polynomial.C_0]⟩
