-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.cfg_param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:20.734397+00:00
-- url     : https://prove2.me/submissions/e878ac96-416c-4aa4-b97e-a02aa8606f2b

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (c : HyperplaneCfg) : cfg (param c)=c := by cases c; rfl
end SoberonConvexBody.BallCompactness
