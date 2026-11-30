-- Prove2me | solution 1 for OlevskiiGram.isCompact_realRankOneCubeEuclideanSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:06:15.580364+00:00
-- url     : https://prove2.me/submissions/8fb63f34-5226-4bf6-a72f-88d40a6fc8ea

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_63.hex_64.Thm_OlevskiiGram_isCompact_realUnitCube
import Theorems.hex_17.hex_b3.Thm_OlevskiiGram_continuous_matrixToEuclidean_realRankOne

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] :
    IsCompact (realRankOneCubeEuclideanSet d) := by
  have himage :
      Set.image (fun q : d → ℝ => matrixToEuclidean (realRankOne q))
          {q : d → ℝ | InRealUnitCube q} =
        realRankOneCubeEuclideanSet d := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨realRankOne q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨R, ⟨q, hq, hR⟩, hv⟩
      refine ⟨q, hq, ?_⟩
      rw [← hv, hR]
  rw [← himage]
  exact isCompact_realUnitCube.image continuous_matrixToEuclidean_realRankOne
end OlevskiiGram
