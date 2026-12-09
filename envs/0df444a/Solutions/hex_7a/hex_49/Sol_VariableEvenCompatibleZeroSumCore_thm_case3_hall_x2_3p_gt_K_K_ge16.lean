-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_K_ge16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:34:55.66309+00:00
-- url     : https://prove2.me/submissions/ee8fe5ed-a70c-4fea-9c1c-1167792c7cf1

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K Mtot i di d_partner sum_other : Nat)
    (hK : 16 ≤ K) (hM : Mtot ≤ 6) (hi : 2 ≤ i) (hd_pos : 1 ≤ d_partner)
    (hord : d_partner ≤ di)
    (hother_i4 : 4 ≤ i → 3 * di ≤ sum_other) :
    (i ≤ 3 ∧ 3 * i ≤ K - Mtot) ∨ (4 ≤ i ∧ 3 ≤ sum_other) := by
  by_cases hi3 : i ≤ 3
  · exact Or.inl ⟨hi3, by omega⟩
  · have hi4 : 4 ≤ i := by omega
    have h3di : 3 * di ≤ sum_other := hother_i4 hi4
    clear hother_i4
    exact Or.inr ⟨hi4, by omega⟩
