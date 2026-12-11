-- Prove2me | solution 2 for Z2LgtPetzWilsonV2.infidelity_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:25:47.338434+00:00
-- url     : https://prove2.me/submissions/5e7c9085-60be-44b3-a18a-0f9b95bca442

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (F S : Int) (h0 : 0 ≤ F) (hFS : F ≤ S) :
    0 ≤ S * S - F * F ∧ S * S - F * F ≤ 2 * S * (S - F) := by
  have hfact : S * S - F * F = (S - F) * (S + F) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : F * S = S * F := Int.mul_comm F S
    rw [hc]
    omega
  have hdiff : 0 ≤ S - F := by omega
  have hsum : 0 ≤ S + F := by omega
  have hle : S + F ≤ 2 * S := by omega
  constructor
  · rw [hfact]
    exact Int.mul_nonneg hdiff hsum
  · rw [hfact]
    have h1 : (S - F) * (S + F) ≤ (S - F) * (2 * S) :=
      Int.mul_le_mul_of_nonneg_left hle hdiff
    have h2 : (S - F) * (2 * S) = 2 * S * (S - F) := Int.mul_comm (S - F) (2 * S)
    omega
