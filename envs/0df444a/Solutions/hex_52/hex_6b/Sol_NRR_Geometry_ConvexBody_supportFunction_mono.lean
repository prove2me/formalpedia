-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:00:31.095705+00:00
-- url     : https://prove2.me/submissions/b97371e7-c5ea-4169-9ffa-b4c90da7ce5c

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {K L : ConvexBody E}
    (hKL : (K : Set E) ⊆ (L : Set E)) (u : E) :
    supportFunction K u ≤ supportFunction L u := by
  apply K.supportFunction_le
  intro x hx
  exact L.inner_le_supportFunction (hKL hx)
end NRR.Geometry.ConvexBody
