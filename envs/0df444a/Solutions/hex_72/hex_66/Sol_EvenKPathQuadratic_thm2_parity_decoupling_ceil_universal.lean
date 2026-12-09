-- Prove2me | solution 1 for EvenKPathQuadratic.thm2_parity_decoupling_ceil_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:25:01.825603+00:00
-- url     : https://prove2.me/submissions/d40b2fc1-aa9b-4ffb-a6a6-a6ad6396238b

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S
import Theorems.hex_71.hex_61.Thm_EvenKPathQuadratic_ceil_div_nat

open EvenKPathQuadratic

theorem solution (r d : Nat) (hr : r ≥ 1) :
    ((2 * d + 2 * r - 1) / (2 * r) = (d + r - 1) / r) ∧
    ((2 * d + 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r + if d % r = 0 then 1 else 0) ∧
    (d ≥ 1 → (2 * d - 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r) := by
  have hrpos : 0 < r := by omega
  have h2rpos : 0 < 2 * r := by omega
  have hdiv : r * (d / r) + d % r = d := Nat.div_add_mod d r
  have hlt : d % r < r := Nat.mod_lt d hrpos
  have h2div : 2 * r * (d / r) + 2 * (d % r) = 2 * d := by
    have : 2 * r * (d / r) = 2 * (r * (d / r)) := Nat.mul_assoc 2 r (d / r)
    omega
  have h2q : (2 * d) / (2 * r) = d / r := by
    have h1 : 2 * d = 2 * (d % r) + 2 * r * (d / r) := by omega
    rw [h1, Nat.add_mul_div_left _ _ h2rpos, Nat.div_eq_of_lt (by omega : 2 * (d % r) < 2 * r), Nat.zero_add]
  have h2m : (2 * d) % (2 * r) = 2 * (d % r) := by
    have h1 : 2 * d = 2 * (d % r) + 2 * r * (d / r) := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * (d % r) < 2 * r)]
  have hA : (2 * d + 2 * r - 1) / (2 * r) = (d + r - 1) / r := by
    rw [ceil_div_nat (2 * r) (2 * d) (by omega), ceil_div_nat r d hr, h2q, h2m]
    match hm0 : d % r with
    | 0 => simp only [Nat.mul_zero, ↓reduceIte]
    | m' + 1 =>
      have hne1 : ¬ (m' + 1 = 0) := by omega
      have hne2 : ¬ (2 * (m' + 1) = 0) := by omega
      simp only [hne1, hne2, ↓reduceIte]
  have hB : (2 * d + 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r + if d % r = 0 then 1 else 0 := by
    rw [ceil_div_nat r d hr]
    have hnum : 2 * d + 1 + 2 * r - 1 = 2 * (d % r) + 2 * r * (d / r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hnum, Nat.add_mul_div_left _ _ h2rpos, Nat.div_eq_of_lt (by omega : 2 * (d % r) < 2 * r), Nat.zero_add]
    match hm0 : d % r with
    | 0 => simp only [↓reduceIte]
    | m' + 1 =>
      have hne1 : ¬ (m' + 1 = 0) := by omega
      simp only [hne1, ↓reduceIte, Nat.add_zero]
  have hC : d ≥ 1 → (2 * d - 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r := by
    intro hd1
    rw [ceil_div_nat r d hr]
    match hm0 : d % r with
    | 0 =>
      simp only [↓reduceIte]
      have hq1 : d / r ≥ 1 := by
        rcases Nat.eq_or_lt_of_le (Nat.zero_le (d / r)) with h0 | hpos
        · rw [← h0, hm0] at hdiv; omega
        · exact hpos
      have hnum : 2 * d - 1 + 2 * r - 1 = (2 * r - 2) + 2 * r * (d / r) := by omega
      rw [hnum, Nat.add_mul_div_left _ _ h2rpos, Nat.div_eq_of_lt (by omega : 2 * r - 2 < 2 * r), Nat.zero_add]
    | m' + 1 =>
      have hne1 : ¬ (m' + 1 = 0) := by omega
      simp only [hne1, ↓reduceIte]
      have hnum : 2 * d - 1 + 2 * r - 1 = (2 * m') + 2 * r * (d / r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hnum, Nat.add_mul_div_left _ _ h2rpos, Nat.div_eq_of_lt (by omega : 2 * m' < 2 * r), Nat.zero_add]
  exact ⟨hA, hB, hC⟩
