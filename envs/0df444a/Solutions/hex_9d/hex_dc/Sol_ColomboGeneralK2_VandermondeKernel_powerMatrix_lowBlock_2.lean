-- Prove2me | solution 2 for ColomboGeneralK2.VandermondeKernel.powerMatrix_lowBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:14.423082+00:00
-- url     : https://prove2.me/submissions/e5f518fc-70ca-4709-917f-5b120ca53d49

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
theorem solution (m : Nat) (x : Fin (2 * m) → K) :
    (powerMatrix m x).submatrix id (lowColumn m) = Matrix.vandermonde x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
