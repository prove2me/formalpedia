-- Prove2me | solution 1 for Smith.smith_eq_factorizacion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:57.561737+00:00
-- url     : https://prove2.me/submissions/9bff1d38-0942-4830-a1e4-dfd03b3118c7

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_b8.hex_04.Thm_Smith_entrada_factorizacion

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) :
    smith N = (zeta N)ᵀ * (diagPhi N * zeta N) := by
  ext i j; exact (entrada_factorizacion N i j).symm
end Smith
