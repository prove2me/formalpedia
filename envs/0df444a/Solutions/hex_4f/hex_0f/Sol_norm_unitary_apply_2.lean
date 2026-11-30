-- Prove2me | solution 2 for norm_unitary_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:19.649137+00:00
-- url     : https://prove2.me/submissions/75990216-a2e8-43b3-9d14-acde4da86988

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {U : L2N →L[ℂ] L2N} (hU : U ∈ unitary (L2N →L[ℂ] L2N)) (x : L2N) :
    ‖U x‖ = ‖x‖ := by
  have h : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem hU,
      ContinuousLinearMap.one_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
