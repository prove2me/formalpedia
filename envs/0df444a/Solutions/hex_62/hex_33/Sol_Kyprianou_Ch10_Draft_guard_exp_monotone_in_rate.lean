-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_exp_monotone_in_rate
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:03.605807+00:00
-- url     : https://prove2.me/submissions/28d05978-6297-4c69-82d7-1b4a80b29d35

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
open scoped Topology
theorem solution :
    ∀ (x : ℝ) (q₁ q₂ : ℝ), 0 ≤ x → 0 ≤ q₁ → q₁ ≤ q₂ →
      Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q₂ x
        ≤ Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q₁ x := by
  intro x q₁ q₂ hx hq₁ hq₂
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceExponent
  apply Real.exp_le_exp.2
  have hmul : q₁ * x ≤ q₂ * x := mul_le_mul_of_nonneg_right hq₂ hx
  linarith
