-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_householder_cauchy_schwarz_p2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:02:51.108667+00:00
-- url     : https://prove2.me/submissions/fc29f9be-a297-40a6-b4aa-577415419d7c

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_eb.hex_de.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_sq_nonneg

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (tau S2 D : Int) :
    4 * (D - tau) * (tau + S2) ≤ (D + S2) * (D + S2) := by
  have hsq : 0 ≤ (D - 2 * tau - S2) * (D - 2 * tau - S2) := int_sq_nonneg _
  have hid : (D + S2) * (D + S2) - 4 * (D - tau) * (tau + S2) =
      (D - 2 * tau - S2) * (D - 2 * tau - S2) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have c1 : 2 * tau * (2 * tau) = 4 * (tau * tau) := by
      have h4 : (2 : Int) * 2 = 4 := rfl; rw [← h4]; ac_rfl
    have c2 : D * S2 = S2 * D := Int.mul_comm _ _
    have c3 : D * (2 * tau) = 2 * (D * tau) := by ac_rfl
    have c4 : 2 * tau * D = 2 * (D * tau) := by ac_rfl
    have c5 : 2 * tau * S2 = 2 * (S2 * tau) := by ac_rfl
    have c6 : S2 * (2 * tau) = 2 * (S2 * tau) := by ac_rfl
    have c7 : 4 * D * tau = 4 * (D * tau) := Int.mul_assoc _ _ _
    have c8 : 4 * D * S2 = 4 * (S2 * D) := by ac_rfl
    have c9 : 4 * tau * tau = 4 * (tau * tau) := Int.mul_assoc _ _ _
    have c10 : 4 * tau * S2 = 4 * (S2 * tau) := by ac_rfl
    omega
  omega
