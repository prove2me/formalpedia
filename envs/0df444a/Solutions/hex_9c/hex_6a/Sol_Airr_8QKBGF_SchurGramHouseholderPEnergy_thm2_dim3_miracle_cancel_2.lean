-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:58:26.944329+00:00
-- url     : https://prove2.me/submissions/c7f20a7a-a32f-4197-91b7-cd6c1dec840d

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (tau z S : Int) :
    S * (tau * tau + S * tau + z) + (S - tau) * (S * tau + 2 * z)
      - 2 * (S - tau) * (tau * tau + S * tau + z) = 2 * tau * tau * tau + S * z := by
  have e1 : (S - tau) * (S * tau + 2 * z) =
      S * (S * tau) + 2 * (S * z) - tau * (S * tau) - 2 * (tau * z) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have a1 : S * (2 * z) = 2 * (S * z) := by ac_rfl
    have a2 : tau * (2 * z) = 2 * (tau * z) := by ac_rfl
    omega
  have e2 : (S - tau) * (tau * tau + S * tau + z) =
      S * (tau * tau) + S * (S * tau) + S * z
      - tau * tau * tau - tau * (S * tau) - tau * z := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_assoc]
    omega
  have e3 : S * (tau * tau) = tau * (S * tau) := by ac_rfl
  have e4 : 2 * tau * tau * tau = 2 * (tau * tau * tau) := by ac_rfl
  rw [Int.mul_add, Int.mul_add, e1, Int.mul_assoc 2 (S - tau), e2, e3, e4]
  omega
