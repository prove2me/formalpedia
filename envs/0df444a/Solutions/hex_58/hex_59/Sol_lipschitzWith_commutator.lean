-- Prove2me | solution 1 for lipschitzWith_commutator
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:06:10.298131+00:00
-- url     : https://prove2.me/submissions/d45ea301-25c8-4185-bd28-9ab8fd83ee0a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution {M : ℝ} {c : E →L[ℂ] E} (hc : ‖c‖ ≤ M) :
    LipschitzWith (2 * M).toNNReal (fun x : E →L[ℂ] E => c * x - x * c) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have e : c * x - x * c - (c * y - y * c) = c * (x - y) - (x - y) * c := by noncomm_ring
  rw [e, Real.coe_toNNReal _ (by linarith)]
  calc ‖c * (x - y) - (x - y) * c‖ ≤ ‖c * (x - y)‖ + ‖(x - y) * c‖ := norm_sub_le _ _
    _ ≤ ‖c‖ * ‖x - y‖ + ‖x - y‖ * ‖c‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 * M * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
