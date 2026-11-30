-- Prove2me | solution 1 for OlevskiiGram.dualRepresenter_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:46:15.693664+00:00
-- url     : https://prove2.me/submissions/67080a07-56ec-4905-a374-d23492474f4f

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
import Theorems.hex_10.hex_17.Thm_OlevskiiGram_realDot_dualRepresenter

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) →ₗ[ℝ] ℝ} :
    φ ≠ 0 → dualRepresenter φ ≠ 0 := by
  intro hφ hrep
  apply hφ
  ext x
  have hx := (realDot_dualRepresenter φ x).symm
  simpa [hrep, realDot] using hx
end OlevskiiGram
