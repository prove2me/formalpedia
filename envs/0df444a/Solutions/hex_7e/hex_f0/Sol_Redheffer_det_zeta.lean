-- Prove2me | solution 1 for Redheffer.det_zeta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:23.292325+00:00
-- url     : https://prove2.me/submissions/80600d70-a087-4f6a-bae2-a12622f59d7b

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_2f.hex_62.Thm_Redheffer_zeta_blockTriangular

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) : (zeta N).det = 1 := by
  rw [Matrix.det_of_upperTriangular (zeta_blockTriangular N)]
  simp [zeta]
end Redheffer
