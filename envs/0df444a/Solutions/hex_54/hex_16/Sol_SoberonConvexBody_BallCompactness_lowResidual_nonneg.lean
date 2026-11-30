-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.lowResidual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:05:15.342611+00:00
-- url     : https://prove2.me/submissions/0048d057-77ef-47f6-ab49-8bc8271fad8e

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (p : Param) : 0 ≤ lowResidual p := by unfold lowResidual; positivity
end SoberonConvexBody.BallCompactness
