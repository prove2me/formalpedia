-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.laplaceReciprocalGrowth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:25:08.303099+00:00
-- url     : https://prove2.me/submissions/18802044-fc93-448c-93c9-de8aa4d3dd98

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (D : ℝ → ℝ)
    (hDp : ∀ᶠ θ : ℝ in atTop, 0 < D θ)
    (hLo : Tendsto (fun θ : ℝ => D θ/θ^2) atTop (𝓝 0)) :
    Tendsto (fun θ : ℝ => θ^2 * (1/D θ)) atTop atTop := by
  have hPos : ∀ᶠ θ : ℝ in atTop, (D θ/θ^2) ∈ Ioi (0 : ℝ) := by
    filter_upwards [hDp,eventually_gt_atTop (0:ℝ)] with θ hD hθ
    exact mem_Ioi.2 (div_pos hD (pow_pos hθ _))
  have hOne := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hLo,hPos⟩)
  apply hOne.congr'
  filter_upwards [hDp,eventually_gt_atTop (0:ℝ)] with θ hD hθ
  change (D θ/θ^2)⁻¹ = θ^2 * (1/D θ)
  field_simp [hD.ne',hθ.ne']
