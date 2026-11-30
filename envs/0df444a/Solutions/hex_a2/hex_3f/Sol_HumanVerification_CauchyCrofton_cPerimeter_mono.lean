-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.cPerimeter_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:34:35.250877+00:00
-- url     : https://prove2.me/submissions/b1d11830-5cb7-4e19-a7f3-274376b1845c

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Theorems.hex_f8.hex_ff.Thm_NRR_Geometry_planarPerimeter_mono


set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {K L : Body} (hKL : (K : Set Point2) ⊆ (L : Set Point2)) :
    cPerimeter K ≤ cPerimeter L :=
  ENNReal.ofReal_le_ofReal (NRR.Geometry.planarPerimeter_mono hKL)
end HumanVerification.CauchyCrofton
