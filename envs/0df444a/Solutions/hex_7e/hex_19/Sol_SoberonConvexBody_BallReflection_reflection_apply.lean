-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.reflection_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:09.663041+00:00
-- url     : https://prove2.me/submissions/50606313-a419-43af-bcea-a11d12113f78

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (a : E4) (ha : norm a=1) (x : E4) :
    reflection a ha x=reflectFun a x := rfl
end SoberonConvexBody.BallReflection
