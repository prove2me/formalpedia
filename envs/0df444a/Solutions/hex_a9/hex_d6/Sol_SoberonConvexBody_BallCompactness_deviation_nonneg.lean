-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.deviation_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:29.49029+00:00
-- url     : https://prove2.me/submissions/7a553201-2c26-4ac3-8658-f7036f04d399

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (p : Param) : 0 ≤ deviation p := by unfold deviation; positivity
end SoberonConvexBody.BallCompactness
