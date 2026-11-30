-- Prove2me | solution 1 for GaussianSobolev.clm_zero_of_vanishes_inward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:07.39929+00:00
-- url     : https://prove2.me/submissions/07ec3d6c-7edc-49e0-a185-5f3cf4616ac7

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {x : E n} (hx_ne : x ≠ 0)
    (L : E n →L[ℝ] ℝ) (hL_x : L x = 0)
    (hL_perp : ∀ w, @inner ℝ (E n) _ x w = 0 → L w = 0) :
    L = 0 := by
  ext v
  -- Decompose v = ax + w where w ⊥ x
  let a : ℝ := @inner ℝ (E n) _ x v / ‖x‖^2
  let w : E n := v - a • x
  have hw_perp : @inner ℝ (E n) _ x w = (0 : ℝ) := by
    simp only [w, a, inner_sub_right, inner_smul_right]
    have h : @inner ℝ (E n) _ x x = ‖x‖^2 := real_inner_self_eq_norm_sq x
    rw [h]; field_simp; ring
  have hL_w : L w = 0 := hL_perp w hw_perp
  have hv_decomp : v = a • x + w := by simp only [w]; module
  calc L v = L (a • x + w) := by rw [hv_decomp]
    _ = a • L x + L w := by simp only [map_add, map_smul]
    _ = a • 0 + 0 := by rw [hL_x, hL_w]
    _ = 0 := by simp
end GaussianSobolev
