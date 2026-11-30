-- Prove2me | solution 1 for OlevskiiGram.matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:12:06.956805+00:00
-- url     : https://prove2.me/submissions/f505a24f-d1c8-4c62-b093-dae6897532df

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_de.hex_60.Thm_OlevskiiGram_matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner
import Theorems.hex_e9.hex_ed.Thm_OlevskiiGram_closedConvexHull_eq_convexHull_of_isCompact
import Theorems.hex_7e.hex_a6.Thm_OlevskiiGram_isCompact_realRankOneCubeEuclideanSet


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℝ) (hT : RealSymmetric T)
    (hTbetween : RealLoewnerBetweenZeroAndOne T) :
    matrixToEuclidean T ∈ convexHull ℝ (realRankOneCubeEuclideanSet d) := by
  have hclosed :=
    matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner T hT hTbetween
  rwa [closedConvexHull_eq_convexHull_of_isCompact
    (isCompact_realRankOneCubeEuclideanSet (d := d))] at hclosed
end OlevskiiGram
