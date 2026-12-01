-- Prove2me | solution 1 for Smith.smithF_eq_factorizacion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:52.721569+00:00
-- url     : https://prove2.me/submissions/f7d0f51c-f0a4-439f-8f66-e7c60688fb7e

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_7f.hex_96.Thm_Smith_entrada_factorizacion_general

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (f g : ℕ → ℤ)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    smithF N f = (zeta N)ᵀ * (diagG N g * zeta N) := by
  ext i j; exact (entrada_factorizacion_general N f g hyp i j).symm
end Smith
