-- Prove2me | solution 1 for Smith.smith_determinant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:40.773478+00:00
-- url     : https://prove2.me/submissions/f9412afd-b161-49cc-b337-e93f2e64c2d2

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_71.hex_f3.Thm_Smith_smith_eq_factorizacion
import Theorems.hex_43.hex_00.Thm_Smith_det_diagPhi
import Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta


set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) :
    (smith N).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by
  rw [smith_eq_factorizacion, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
      det_zeta, det_diagPhi]
  ring
end Smith
