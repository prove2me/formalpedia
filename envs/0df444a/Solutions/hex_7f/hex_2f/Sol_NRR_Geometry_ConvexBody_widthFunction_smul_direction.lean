-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.widthFunction_smul_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:09:59.439436+00:00
-- url     : https://prove2.me/submissions/f27498e0-0faf-4184-a5c8-a4815363c4a2

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_f3.hex_07.Thm_NRR_Geometry_ConvexBody_widthFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (c : ℝ) (u : E) :
    widthFunction K (c • u) = |c| * widthFunction K u := by
  rcases le_total 0 c with hc | hc
  · rw [widthFunction_smul_direction_of_nonneg K hc u, abs_of_nonneg hc]
  · have h : c • u = -((-c) • u) := by rw [neg_smul, neg_neg]
    rw [h, widthFunction_neg,
      widthFunction_smul_direction_of_nonneg K (by linarith : (0:ℝ) ≤ -c) u,
      abs_of_nonpos hc]
end NRR.Geometry.ConvexBody
