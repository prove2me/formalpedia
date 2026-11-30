-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.det_powerMatrix_lowBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:46.398549+00:00
-- url     : https://prove2.me/submissions/4ce9b673-344c-4ffe-837a-8e0e3a9f06ab

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_9d.hex_dc.Thm_ColomboGeneralK2_VandermondeKernel_powerMatrix_lowBlock

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K) :
    ((powerMatrix m x).submatrix id (lowColumn m)).det =
      ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [powerMatrix_lowBlock, Matrix.det_vandermonde]
end ColomboGeneralK2.VandermondeKernel
