-- Prove2me | solution 1 for SmithLCM.smithR_eq_factorizacion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:35.159258+00:00
-- url     : https://prove2.me/submissions/e5c5c2fa-2085-4611-887a-29f1810a411a

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_ab.hex_8e.Thm_SmithLCM_entrada_factorizacion_R

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (f g : ℕ → R)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    smithR N f = (zetaR (R := R) N)ᵀ * (diagR N g * zetaR (R := R) N) := by
  ext i j
  exact (entrada_factorizacion_R N f g hyp i j).symm
end SmithLCM
