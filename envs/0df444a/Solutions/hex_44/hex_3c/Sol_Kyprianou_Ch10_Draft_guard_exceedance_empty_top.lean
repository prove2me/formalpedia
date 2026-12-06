-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_exceedance_empty_top
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T02:42:28.820401+00:00
-- url     : https://prove2.me/submissions/5d6caae8-71d9-4cae-be15-ae56018d8096

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Time → ℝ) (q : Kyprianou.Ch10.Time),
      q ≠ 0 →
      ({theta : Kyprianou.Ch10.Time | (q : ℝ) ≤ psi theta} = ∅) →
      Kyprianou.Ch10.Progeny.rightInverse psi q = (⊤ : Kyprianou.Ch10.Mass) := by
  intro psi q hq h
  classical
  have hset : ((fun theta : Kyprianou.Ch10.Time => (theta : Kyprianou.Ch10.Mass)) ''
      {theta : Kyprianou.Ch10.Time | (q : ℝ) ≤ psi theta}) = (∅ : Set Kyprianou.Ch10.Mass) := by
    rw [h]
    simp
  rw [Kyprianou.Ch10.Progeny.rightInverse]
  rw [if_neg hq]
  rw [hset]
  exact WithTop.sInf_empty
