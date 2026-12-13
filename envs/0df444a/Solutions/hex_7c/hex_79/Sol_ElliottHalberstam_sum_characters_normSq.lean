-- Prove2me | solution 1 for ElliottHalberstam.sum_characters_normSq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.887217+00:00
-- url     : https://prove2.me/submissions/3f217f26-2991-44b6-a6ed-14937e8d8ac1

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_75.hex_66.Thm_ElliottHalberstam_sum_conj_char_mul_char

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (U : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 =
      q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  calc ∑ χ : DirichletCharacter ℂ q, ∑ j : ZMod q, ∑ j' : ZMod q,
        χ j * U j * ((starRingEnd ℂ) (χ j') * (starRingEnd ℂ) (U j'))
      = ∑ j : ZMod q, ∑ j' : ZMod q, U j * (starRingEnd ℂ) (U j') *
          ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun j' _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun χ _ ↦ by ring
    _ = ∑ j : ZMod q, if IsUnit j then (q.totient : ℂ) * (U j * (starRingEnd ℂ) (U j))
          else 0 := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp_rw [sum_conj_char_mul_char]
        rw [sum_eq_single j (fun j' _ hne ↦ by simp [hne]) (by simp)]
        by_cases hu : IsUnit j
        · simp [hu]; ring
        · simp [hu]
    _ = (q.totient : ℂ) * ∑ j : ZMod q with IsUnit j, U j * (starRingEnd ℂ) (U j) := by
        rw [← sum_filter, mul_sum]
