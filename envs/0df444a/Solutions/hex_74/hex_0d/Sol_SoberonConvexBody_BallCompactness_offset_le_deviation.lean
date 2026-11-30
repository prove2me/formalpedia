-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.offset_le_deviation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:50.390754+00:00
-- url     : https://prove2.me/submissions/cb9c25ab-4f1c-468e-b6ab-a6f790da7b3d

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (p : Param) (i : Fin 4) : |p.2 i| ≤ deviation p := by
  have h : |p.2 i| ≤ ∑ j : Fin 4, |p.2 j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (p.2 j)) (Finset.mem_univ i)
  have hp : 0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
      if j=k then 0 else |inner Real (p.1 j) (p.1 k)| := by positivity
  unfold deviation
  linarith
end SoberonConvexBody.BallCompactness
