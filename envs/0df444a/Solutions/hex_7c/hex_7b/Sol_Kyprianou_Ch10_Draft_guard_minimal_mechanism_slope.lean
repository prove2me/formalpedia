-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.560479+00:00
-- url     : https://prove2.me/submissions/a581fe78-6cdc-438f-b255-e67653007ca1

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
import Mathlib.Data.EReal.Inv
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter
theorem solution :
    ∀ (kappa : ℝ≥0),
      Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa) (-(kappa : ℝ)) := by
  intro kappa
  unfold Kyprianou.Ch10.HasRightSlope
  have hval : ∀ theta : ℝ≥0, 0 < theta →
      (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta
          - Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa 0) / (theta : ℝ) = -(kappa : ℝ) := by
    intro theta hθ
    have hθne : (theta : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hθ)
    simp only [Kyprianou.Ch10.Wormhole.minimalMechanismPsi]
    rw [div_eq_iff hθne]
    simp only [NNReal.coe_zero]
    ring
  have hconst : Tendsto (fun _ : ℝ≥0 => (-(kappa : ℝ) : EReal))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhds (-(kappa : ℝ) : EReal)) := tendsto_const_nhds
  refine (Filter.tendsto_congr' ?_).mpr hconst
  filter_upwards [self_mem_nhdsWithin] with theta hθ
  rw [← EReal.coe_sub, ← EReal.coe_div, hval theta hθ, ← EReal.coe_neg]
