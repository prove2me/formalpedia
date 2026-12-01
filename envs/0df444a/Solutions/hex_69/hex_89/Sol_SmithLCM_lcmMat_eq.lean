-- Prove2me | solution 1 for SmithLCM.lcmMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:25.368163+00:00
-- url     : https://prove2.me/submissions/c167e8fe-8dca-42b2-af0d-cec88c715d81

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
theorem _root_.solution (N : ℕ) :
    lcmMat N = diagId N * smithR N (fun m => (1 : ℚ) / m) * diagId N := by
  ext i j
  -- `Matrix.diagonal_mul` / `Matrix.mul_diagonal` evitan tener que sumar a mano:
  -- multiplicar por una diagonal es escalar la fila y la columna, nada más.
  simp only [diagId, Matrix.mul_diagonal, Matrix.diagonal_mul, smithR, lcmMat]
  have hgpos : 0 < Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hgQ : ((Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hgpos.ne'
  -- la única aritmética de verdad: lcm·gcd = i·j
  have hmulQ : ((Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℚ)
        * ((Nat.lcm ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℚ)
      = (((i : ℕ) + 1 : ℕ) : ℚ) * (((j : ℕ) + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm ((i : ℕ) + 1) ((j : ℕ) + 1)
  field_simp
  linear_combination hmulQ
end SmithLCM
