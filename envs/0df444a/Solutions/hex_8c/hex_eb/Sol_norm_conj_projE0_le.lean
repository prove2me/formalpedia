-- Prove2me | solution 1 for norm_conj_projE0_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:52:57.551011+00:00
-- url     : https://prove2.me/submissions/ab6fe8ed-f596-49ba-a915-d52671c55477

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_04.hex_34.Thm_norm_projE0_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {W V : L2N →L[ℂ] L2N} (hW : W ∈ unitary (L2N →L[ℂ] L2N))
    (hV : V ∈ unitary (L2N →L[ℂ] L2N)) :
    ‖star W * projE0 * W‖ ≤ 1 ∧
      ‖star W * projE0 * W - star V * projE0 * V‖ ≤ 2 * ‖W - V‖ := by
  constructor
  · rw [CStarRing.norm_mul_mem_unitary _ hW,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW)]
    exact norm_projE0_le
  · have heq : star W * projE0 * W - star V * projE0 * V =
        star (W - V) * projE0 * W + star V * projE0 * (W - V) := by
      simp only [ContinuousLinearMap.star_eq_adjoint, map_sub, sub_mul, mul_sub]
      noncomm_ring
    rw [heq]
    calc ‖star (W - V) * projE0 * W + star V * projE0 * (W - V)‖
        ≤ ‖star (W - V) * projE0 * W‖ + ‖star V * projE0 * (W - V)‖ := norm_add_le _ _
      _ = ‖star (W - V) * projE0‖ + ‖projE0 * (W - V)‖ := by
          rw [CStarRing.norm_mul_mem_unitary _ hW, mul_assoc,
            CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hV)]
      _ ≤ ‖W - V‖ * 1 + 1 * ‖W - V‖ := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
          · rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
            gcongr; exact norm_projE0_le
          · gcongr; exact norm_projE0_le
      _ = 2 * ‖W - V‖ := by ring
