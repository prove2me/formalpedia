-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_nested_pigeonhole_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:12:15.476144+00:00
-- url     : https://prove2.me/submissions/03c07012-ad9f-46ac-8e4b-e909d7480599

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_4b.hex_a6.Thm_GoodSlopesFiniteRingsCore_sumList_le_len_mul_max
import Theorems.hex_4c.hex_09.Thm_GoodSlopesFiniteRingsCore_sumList_le_pred_if_zero_mem

open GoodSlopesFiniteRingsCore

theorem solution (q M : Nat) (xs : List Nat)
    (hlen : xs.length = q)
    (hle : ∀ x ∈ xs, x ≤ M)
    (hgt : (q - 1) * M < sumList xs) :
    (∀ x ∈ xs, 1 ≤ x) ∧ (q - 1) * M < q * maxList xs := by
  constructor
  · intro x hx
    match x with
    | 0 =>
      have hbad := sumList_le_pred_if_zero_mem xs M hle hx
      rw [hlen] at hbad
      exact False.elim (Nat.not_lt.mpr hbad hgt)
    | k + 1 => exact Nat.succ_le_succ (Nat.zero_le k)
  · have hmax := sumList_le_len_mul_max xs
    rw [hlen] at hmax
    exact Nat.lt_of_lt_of_le hgt hmax
