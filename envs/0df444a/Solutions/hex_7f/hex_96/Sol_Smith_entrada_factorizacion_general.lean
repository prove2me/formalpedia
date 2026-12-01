-- Prove2me | solution 1 for Smith.entrada_factorizacion_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:17.963153+00:00
-- url     : https://prove2.me/submissions/31bc350d-0233-4d18-8130-bff0a1575305

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_7b.hex_50.Thm_Smith_diagG_mul_zeta

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (f g : ℕ → ℤ)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) (i j : Fin N) :
    ((zeta N)ᵀ * (diagG N g * zeta N)) i j = smithF N f i j := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, diagG_mul_zeta N g, zeta]
  have key : (∑ x : Fin N, (if (x : ℕ) + 1 ∣ (i : ℕ) + 1 then (1 : ℤ) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((x : ℕ) + 1) else 0))
      = ∑ x : Fin N,
          (if (x : ℕ) + 1 ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then g ((x : ℕ) + 1) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : (x : ℕ) + 1 ∣ (i : ℕ) + 1 <;> by_cases h2 : (x : ℕ) + 1 ∣ (j : ℕ) + 1 <;>
      simp [h1, h2, Nat.dvd_gcd_iff]
  rw [key]
  have hgcdpos : 1 ≤ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgcdle : Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) ≤ N := by
    have := Nat.gcd_le_left ((j : ℕ) + 1) (show 0 < (i : ℕ) + 1 by omega)
    omega
  have hbridge : (∑ x : Fin N,
        if (x : ℕ) + 1 ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then g ((x : ℕ) + 1) else 0)
      = ∑ d ∈ Nat.divisors (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)), g d := by
    rw [Fin.sum_univ_eq_sum_range
      (fun x => if x + 1 ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then g (x + 1) else 0)]
    rw [← Finset.sum_filter]
    set m := Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)
    have hset : (Finset.range N).filter (fun x => x + 1 ∣ m) = (Nat.divisors m).image (· - 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨hxN, hdvd⟩
        refine ⟨x + 1, ⟨hdvd, by omega⟩, by omega⟩
      · rintro ⟨d, ⟨hdvd, hmne⟩, hd⟩
        have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        refine ⟨by omega, ?_⟩
        have heq2 : d - 1 + 1 = d := by omega
        rw [hd.symm, heq2]; exact hdvd
    rw [hset, Finset.sum_image]
    · apply Finset.sum_congr rfl; intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hde : d - 1 + 1 = d := by omega
      rw [hde]
    · intro a ha b hb hab
      simp only at hab
      have hapos : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (by omega)
      have hbpos : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega)
      omega
  rw [hbridge, ← hyp _ hgcdpos]
  rfl
end Smith
