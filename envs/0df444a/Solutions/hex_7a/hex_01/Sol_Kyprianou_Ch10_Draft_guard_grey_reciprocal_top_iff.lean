-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_grey_reciprocal_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.590125+00:00
-- url     : https://prove2.me/submissions/c66511af-f6ab-4fca-b301-3b8a729e2f63

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters) (theta : ℝ≥0),
      Kyprianou.Ch10.reciprocalAbsMechanism T theta = ⊤ ↔
        Kyprianou.Ch10.Mechanism.psi T theta = 0 := by
  intro T theta
  constructor
  · intro h
    by_cases hz : Kyprianou.Ch10.Mechanism.psi T theta = 0
    · exact hz
    · have hne : Kyprianou.Ch10.reciprocalAbsMechanism T theta ≠ ⊤ := by
        rw [Kyprianou.Ch10.reciprocalAbsMechanism, if_neg hz]
        exact ENNReal.ofReal_ne_top
      exact absurd h hne
  · intro hz
    simp [Kyprianou.Ch10.reciprocalAbsMechanism, hz]
