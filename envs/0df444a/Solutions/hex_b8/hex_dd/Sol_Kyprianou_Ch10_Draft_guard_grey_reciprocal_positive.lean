-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_grey_reciprocal_positive
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:11:23.605751+00:00
-- url     : https://prove2.me/submissions/9552bec5-1d1d-4407-a55a-134fbbeee45a

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi T theta ≠ 0 →
        0 < Kyprianou.Ch10.reciprocalAbsMechanism T theta := by
  intro T theta h
  have hne : |Kyprianou.Ch10.Mechanism.psi T theta| ≠ 0 := by
    intro habs
    exact h (abs_eq_zero.mp habs)
  have habs : 0 < |Kyprianou.Ch10.Mechanism.psi T theta| :=
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  have hdiv : 0 < 1 / |Kyprianou.Ch10.Mechanism.psi T theta| :=
    div_pos (by norm_num) habs
  rw [Kyprianou.Ch10.reciprocalAbsMechanism, if_neg h]
  exact ENNReal.ofReal_pos.mpr hdiv
