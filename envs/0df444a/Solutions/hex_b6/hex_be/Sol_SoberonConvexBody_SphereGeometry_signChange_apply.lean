-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.signChange_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:34.050602+00:00
-- url     : https://prove2.me/submissions/0d28b1cb-6060-4128-b8e4-f94668b6d24c

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (s : SignQuad) (x : V) (i : Fin 4) :
    signChange s x i = signFactor (quadPattern s i) * x i := rfl
end SoberonConvexBody.SphereGeometry
