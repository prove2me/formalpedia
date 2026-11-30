-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:27.908443+00:00
-- url     : https://prove2.me/submissions/a71b9731-438e-41cc-a5bb-134ac81f29dc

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
omit [Field K]
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution {rows low high : Type*}
    (L : Matrix rows low K) (H : Matrix rows high K) (i : rows) (j : high) :
    horizontalBlocks L H i (Sum.inr j) = H i j :=
  rfl
end ColomboGeneralK2.VandermondeKernel
