-- Prove2me | solution 1 for Smith.entrada_factorizacion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:21.434168+00:00
-- url     : https://prove2.me/submissions/77bf5518-7742-4b2e-b793-e124af7f33d4

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_14.hex_47.Thm_Smith_diagPhi_mul_zeta
import Theorems.hex_38.hex_51.Thm_Smith_fin_sum_eq_divisors_sum_phi

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (i j : Fin N) :
    ((zeta N)ᵀ * (diagPhi N * zeta N)) i j = smith N i j := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, diagPhi_mul_zeta, zeta]
  have key : (∑ x : Fin N, (if (x : ℕ) + 1 ∣ (i : ℕ) + 1 then (1 : ℤ) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then (Nat.totient ((x : ℕ) + 1) : ℤ) else 0))
      = ∑ x : Fin N,
          (if (x : ℕ) + 1 ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)
           then (Nat.totient ((x : ℕ) + 1) : ℤ) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : (x : ℕ) + 1 ∣ (i : ℕ) + 1 <;> by_cases h2 : (x : ℕ) + 1 ∣ (j : ℕ) + 1 <;>
      simp [h1, h2, Nat.dvd_gcd_iff]
  rw [key]
  have hgcdpos : 1 ≤ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgcdle : Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) ≤ N := by
    have := Nat.gcd_le_left ((j : ℕ) + 1) (show 0 < (i : ℕ) + 1 by omega)
    omega
  rw [fin_sum_eq_divisors_sum_phi N (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)) hgcdpos hgcdle]
  rw [← Nat.cast_sum, Nat.sum_totient]
  rfl
end Smith
