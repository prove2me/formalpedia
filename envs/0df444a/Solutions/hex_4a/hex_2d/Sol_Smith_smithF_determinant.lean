-- Prove2me | solution 1 for Smith.smithF_determinant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:29.177158+00:00
-- url     : https://prove2.me/submissions/10b8b4c7-7fc9-40ca-9bb0-1fa41e8e8a19

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_8c.hex_88.Thm_Smith_smithF_eq_factorizacion
import Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta


set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (f g : ℕ → ℤ)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    (smithF N f).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by
  rw [smithF_eq_factorizacion N f g hyp, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
      det_zeta]
  have hdiag : (diagG N g).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by
    unfold diagG; exact Matrix.det_diagonal
  rw [hdiag]; ring
end Smith
