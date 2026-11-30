-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.powerMatrix_lowBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:36.299215+00:00
-- url     : https://prove2.me/submissions/767e862e-0e99-4dce-a17f-7ec17e76d993

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K) :
    (powerMatrix m x).submatrix id (lowColumn m) = Matrix.vandermonde x := by
  ext i j
  rfl
end ColomboGeneralK2.VandermondeKernel
