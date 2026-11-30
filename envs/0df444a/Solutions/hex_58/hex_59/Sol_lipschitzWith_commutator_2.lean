-- Prove2me | solution 2 for lipschitzWith_commutator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:29.709829+00:00
-- url     : https://prove2.me/submissions/e6faf194-7cd4-4d5f-abff-41b638e549b6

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
theorem _root_.solution {M : ℝ} {c : E →L[ℂ] E} (hc : ‖c‖ ≤ M) :
    LipschitzWith (2 * M).toNNReal (fun x : E →L[ℂ] E => c * x - x * c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  have h : c * x - x * c - (c * y - y * c) = c * (x - y) - (x - y) * c := by
    simp only [mul_sub, sub_mul]; abel
  rw [h]
  calc ‖c * (x - y) - (x - y) * c‖ ≤ ‖c * (x - y)‖ + ‖(x - y) * c‖ := norm_sub_le _ _
    _ ≤ ‖c‖ * ‖x - y‖ + ‖x - y‖ * ‖c‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖c‖ * ‖x - y‖ := by ring
    _ ≤ max (2 * M) 0 * ‖x - y‖ := by
        gcongr; exact (by linarith : 2 * ‖c‖ ≤ 2 * M).trans (le_max_left _ _)
