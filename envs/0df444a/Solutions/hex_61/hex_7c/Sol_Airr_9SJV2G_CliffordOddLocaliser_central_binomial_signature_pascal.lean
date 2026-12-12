-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.central_binomial_signature_pascal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:40:22.54936+00:00
-- url     : https://prove2.me/submissions/a6581b0c-71fa-4af0-95b0-3a18597afa41

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem binom_eq_choose_aux : ∀ n k : Nat, binom n k = n.choose k
  | n, 0 => by simp [binom]
  | 0, k+1 => by simp [binom]
  | n+1, k+1 => by
      rw [binom, Nat.choose_succ_succ, binom_eq_choose_aux n k, binom_eq_choose_aux n (k+1)]

theorem sumBinom_eq_aux (m : Nat) : ∀ b, sumBinom m b = ∑ i ∈ Finset.range (b+1), m.choose i
  | 0 => by simp [sumBinom, binom_eq_choose_aux]
  | b+1 => by rw [sumBinom, sumBinom_eq_aux m b, binom_eq_choose_aux, Finset.sum_range_succ _ (b+1)]

theorem solution (r : Nat) (hr : r ≥ 1) :
    sumBinom (2 * r) r = sumBinom (2 * r) (r - 1) + binom (2 * r) r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sumBinom_eq_aux, sumBinom_eq_aux, binom_eq_choose_aux, Finset.sum_range_succ _ (s+1)]
