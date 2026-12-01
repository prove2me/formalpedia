-- Prove2me | solution 1 for SmithLCM.zetaR_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:10.830067+00:00
-- url     : https://prove2.me/submissions/d77b1f7f-1e5c-4aad-bd45-bd522e22a53e

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) : (zetaR (R := R) N).BlockTriangular id := by
  intro i j hij
  simp only [zetaR]
  rw [if_neg]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  simp only [id] at hij
  omega
end SmithLCM
