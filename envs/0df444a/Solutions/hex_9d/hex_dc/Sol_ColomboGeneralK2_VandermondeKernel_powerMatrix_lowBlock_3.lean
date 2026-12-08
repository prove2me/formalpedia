-- Prove2me | solution 3 for ColomboGeneralK2.VandermondeKernel.powerMatrix_lowBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:12.922409+00:00
-- url     : https://prove2.me/submissions/5de32bcc-0fb5-4ad9-8b2a-970b7a5401bb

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold powerMatrix; try unfold submatrix; try unfold lowColumn; first | rfl | omega | ring | norm_num | simp_all | grind)
