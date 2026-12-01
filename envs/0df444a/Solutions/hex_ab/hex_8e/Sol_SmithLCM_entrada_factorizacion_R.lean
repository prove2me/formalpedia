-- Prove2me | solution 1 for SmithLCM.entrada_factorizacion_R
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:58.039341+00:00
-- url     : https://prove2.me/submissions/0b93afe3-532a-4dd5-a88f-5bc6ccdcb6cf

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_65.hex_7f.Thm_SmithLCM_diagR_mul_zetaR
import Theorems.hex_08.hex_5c.Thm_SmithLCM_fin_sum_eq_divisors_sum

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (f g : ℕ → R)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) (i j : Fin N) :
    ((zetaR (R := R) N)ᵀ * (diagR N g * zetaR (R := R) N)) i j = smithR N f i j := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, diagR_mul_zetaR N g, zetaR]
  have key : (∑ x : Fin N, (if (x : ℕ) + 1 ∣ (i : ℕ) + 1 then (1 : R) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((x : ℕ) + 1) else 0))
      = ∑ x : Fin N,
          (if (x : ℕ) + 1 ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then g ((x : ℕ) + 1) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : (x : ℕ) + 1 ∣ (i : ℕ) + 1 <;> by_cases h2 : (x : ℕ) + 1 ∣ (j : ℕ) + 1 <;>
      simp [h1, h2, Nat.dvd_gcd_iff]
  rw [key]
  have hgcdpos : 1 ≤ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgcdle : Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) ≤ N := by
    have := Nat.gcd_le_left (m := (i : ℕ) + 1) ((j : ℕ) + 1) (by omega)
    have hi := i.isLt
    omega
  rw [fin_sum_eq_divisors_sum N _ g hgcdpos hgcdle]
  exact (hyp _ hgcdpos).symm
end SmithLCM
