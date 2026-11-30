-- Prove2me | solution 1 for OlevskiiGram.realLoewnerBetweenZeroAndOne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:13.519417+00:00
-- url     : https://prove2.me/submissions/278ee415-646f-4ebc-bc42-454c12ac0e31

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
import Theorems.hex_55.hex_39.Thm_OlevskiiGram_realPSD_zero
import Theorems.hex_92.hex_32.Thm_OlevskiiGram_realPSD_one

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n] :
    RealLoewnerBetweenZeroAndOne (1 : Matrix n n ℝ) := by
  exact ⟨realPSD_one, by
    simpa [RealLoewnerLE] using (realPSD_zero : RealPSD (0 : Matrix n n ℝ))⟩
end OlevskiiGram
