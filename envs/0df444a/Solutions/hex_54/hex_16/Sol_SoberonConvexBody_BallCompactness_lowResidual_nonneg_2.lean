-- Prove2me | solution 2 for SoberonConvexBody.BallCompactness.lowResidual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:29.880415+00:00
-- url     : https://prove2.me/submissions/6e452152-64de-4738-a011-254a49741ca5

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
theorem solution (p : Param) : 0 ≤ lowResidual p := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
