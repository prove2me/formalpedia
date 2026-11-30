-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.hPerimeter_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:21.994815+00:00
-- url     : https://prove2.me/submissions/f4ea8afc-12c9-4d88-be19-0418f5c565db

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) :
    hPerimeter K = (μH[1] : Measure Point2) (frontier (K : Set Point2)) := rfl
end HumanVerification.CauchyCrofton
