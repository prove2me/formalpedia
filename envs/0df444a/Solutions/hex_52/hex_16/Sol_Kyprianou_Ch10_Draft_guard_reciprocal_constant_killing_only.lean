-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_reciprocal_constant_killing_only
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:02.234956+00:00
-- url     : https://prove2.me/submissions/1e5d5ab5-dc11-4ade-a43f-b97abbecce7a

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (q : ℝ≥0) (theta : ℝ≥0), 0 < q →
      Kyprianou.Ch10.reciprocalAbsMechanism
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta
        = ENNReal.ofReal (1 / |-(q : ℝ)|) := by
  intro q theta hq
  have hq0 : (q : ℝ) ≠ 0 := by
    have hqr : (0 : ℝ) < (q : ℝ) := NNReal.coe_pos.mpr hq
    exact ne_of_gt hqr
  have hpsi : Kyprianou.Ch10.Mechanism.psi
      (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta = -(q : ℝ) := by
    have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ∂
        (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q).jumps) = 0 := by
      simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
            Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    simp only [Kyprianou.Ch10.Mechanism.psi]
    rw [hj]
    simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
          Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
  have hne : Kyprianou.Ch10.Mechanism.psi
      (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta ≠ 0 := by
    rw [hpsi]
    intro hz
    have hz' : (q : ℝ) = 0 := neg_eq_zero.mp hz
    exact hq0 hz'
  rw [Kyprianou.Ch10.reciprocalAbsMechanism, if_neg hne]
  simp only [hpsi]
