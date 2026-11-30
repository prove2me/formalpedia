-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:13:22.796754+00:00
-- url     : https://prove2.me/submissions/43576b65-9031-4e87-8dbe-c612310aabdf

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    supportFunction K (c • u) = c * supportFunction K u := by
  apply le_antisymm
  · -- `h_K(c u) ≤ c · h_K(u)`
    apply K.supportFunction_le
    intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (K.inner_le_supportFunction hx) hc
  · -- `c · h_K(u) ≤ h_K(c u)` via a support point in direction `u`
    obtain ⟨x, hx, hxeq⟩ := K.exists_supportPoint u
    calc c * supportFunction K u = c * (inner ℝ x u : ℝ) := by rw [hxeq]
      _ = (inner ℝ x (c • u) : ℝ) := by rw [real_inner_smul_right]
      _ ≤ supportFunction K (c • u) := K.inner_le_supportFunction hx
end NRR.Geometry.ConvexBody
