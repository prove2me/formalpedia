-- Prove2me | solution 1 for OpenAISunflowersSharpExt.lemma81_remaining_degree_degeneration_and_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:09:42.681114+00:00
-- url     : https://prove2.me/submissions/51e9b850-58c2-489b-ad76-d24ea5b41bcd

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_65.hex_4c.Thm_OpenAISunflowersSharpExt_prime_dvd_binom
import Theorems.hex_7b.hex_46.Thm_OpenAISunflowersSharpExt_sumShiftSq_eq
import Theorems.hex_8a.hex_bd.Thm_OpenAISunflowersSharpExt_sumShiftSq_eq_zero_iff
import Theorems.hex_f2.hex_d6.Thm_OpenAISunflowersSharpExt_sumShiftSq_nonneg

open OpenAISunflowersSharpExt

theorem solution (x0 : Int) (xs : List Int) :
    (sumInt xs = (xs.length : Int) * x0 →
      sumSqInt xs - (xs.length : Int) * (x0 * x0) = sumShiftSqInt x0 xs ∧
      0 ≤ sumSqInt xs - (xs.length : Int) * (x0 * x0) ∧
      (sumSqInt xs = (xs.length : Int) * (x0 * x0) ↔ ∀ x ∈ xs, x = x0)) ∧
    (∀ p j : Nat, IsPrime p → 1 ≤ j → j < p → p ∣ binomNat p j) ∧
    (checkFrobeniusPrimePowers32 = true) := by
  refine ⟨?_, ?_, rfl⟩
  · intro hsum
    have hsh := sumShiftSq_eq x0 xs
    have h2 : 2 * x0 * sumInt xs = 2 * ((xs.length : Int) * (x0 * x0)) := by
      rw [hsum]; ac_rfl
    have hid : sumSqInt xs - (xs.length : Int) * (x0 * x0) = sumShiftSqInt x0 xs := by
      rw [hsh, h2]; omega
    refine ⟨hid, by rw [hid]; exact sumShiftSq_nonneg x0 xs, ?_⟩
    constructor
    · intro hsq
      have hz : sumShiftSqInt x0 xs = 0 := by omega
      exact (sumShiftSq_eq_zero_iff x0 xs).mp hz
    · intro hall
      have hz : sumShiftSqInt x0 xs = 0 := (sumShiftSq_eq_zero_iff x0 xs).mpr hall
      omega
  · intro p j hp hj1 hjp
    exact prime_dvd_binom p j hp hj1 hjp
