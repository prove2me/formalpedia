-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:32:04.774845+00:00
-- url     : https://prove2.me/submissions/f5ac52e7-6708-4c7a-9a05-1554ed8656f7

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry.ConvexBody
namespace SupportFunctionContinuousFamily
theorem _root_.solution (K : ConvexBody E) :
    SupportFunctionContinuousFamily (fun _ : α => K) :=
  K.continuous_supportFunction.comp continuous_snd
end SupportFunctionContinuousFamily
end NRR.Geometry.ConvexBody
