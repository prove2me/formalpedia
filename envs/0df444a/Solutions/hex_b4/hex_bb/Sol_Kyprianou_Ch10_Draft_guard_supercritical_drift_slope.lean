-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_supercritical_drift_slope
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:04.102801+00:00
-- url     : https://prove2.me/submissions/47d8f4f3-2118-4fca-9d0f-413534567dd1

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
import Mathlib.Data.EReal.Inv
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter
theorem solution :
    Kyprianou.Ch10.SupercriticalMechanism
      (Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1)) := by
  refine ⟨(-(1 : ℝ) : EReal), ?_, ?_⟩
  · unfold Kyprianou.Ch10.HasRightSlope
    have hpsi : ∀ t : ℝ≥0,
        Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1) t
          = -(0 : ℝ≥0) - 1 * (t : ℝ) + (0 : ℝ≥0) * (t : ℝ) ^ (2 : ℕ) / 2 := by
      intro t
      have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand t z ∂
          (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1).jumps) = 0 := by
        simp [Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism,
              Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
      simp only [Kyprianou.Ch10.Mechanism.psi]
      rw [hj]
      simp [Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism,
            Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    have hval : ∀ theta : ℝ≥0, 0 < theta →
        (Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1) theta
            - Kyprianou.Ch10.Mechanism.psi
                (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1) 0) / (theta : ℝ) = -(1 : ℝ) := by
      intro theta hθ
      have hθne : (theta : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hθ)
      rw [hpsi theta, hpsi 0]
      rw [div_eq_iff hθne]
      simp only [NNReal.coe_zero]
      ring
    have hconst : Tendsto (fun _ : ℝ≥0 => (-(1 : ℝ) : EReal))
        (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhds (-(1 : ℝ) : EReal)) := tendsto_const_nhds
    refine (Filter.tendsto_congr' ?_).mpr hconst
    filter_upwards [self_mem_nhdsWithin] with theta hθ
    rw [← EReal.coe_sub, ← EReal.coe_div, hval theta hθ, ← EReal.coe_neg]
  · exact EReal.coe_lt_coe_iff.mpr (by norm_num)
