-- Prove2me | solution 1 for P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:29:29.603883+00:00
-- url     : https://prove2.me/submissions/6999f4d5-c8e7-4cea-9d8f-5f3e6ffb01b1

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
import Theorems.hex_33.hex_b3.Thm_OlevskiiGram_trace_posPart_eq_sum_posPart_eigenvalues

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) :
    (A⁺).trace =
      ∑ i : Fin (Fintype.card n),
        ((realSymmetric_isHermitian A hSym).eigenvalues₀ i)⁺ := by
  have hHerm : A.IsHermitian := realSymmetric_isHermitian A hSym
  calc
    (A⁺).trace = ∑ i : n, (hHerm.eigenvalues i)⁺ :=
      trace_posPart_eq_sum_posPart_eigenvalues A hHerm
    _ = ∑ i : Fin (Fintype.card n), (hHerm.eigenvalues₀ i)⁺ := by
      unfold Matrix.IsHermitian.eigenvalues
      exact Equiv.sum_comp
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm)
        (fun i : Fin (Fintype.card n) => (hHerm.eigenvalues₀ i)⁺)
end OlevskiiGram
