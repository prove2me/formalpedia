-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.486103+00:00
-- url     : https://prove2.me/submissions/477c1fe2-01b2-4159-899e-bb7e8f0bbb16

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
import Mathlib.Data.EReal.Inv
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter
theorem solution :
    ∀ (kappa : ℝ≥0), kappa = 0 →
      Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa) 0 := by
  intro kappa hk
  have hzero : ∀ theta : ℝ≥0, Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta = 0 := by
    intro theta
    simp [Kyprianou.Ch10.Wormhole.minimalMechanismPsi, hk]
  unfold Kyprianou.Ch10.HasRightSlope
  have hconst : Tendsto (fun _ : ℝ≥0 => (0 : EReal))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
  refine (Filter.tendsto_congr' ?_).mpr hconst
  filter_upwards [self_mem_nhdsWithin] with theta hθ
  rw [← EReal.coe_sub, ← EReal.coe_div]
  simp [EReal.coe_zero, hzero]
