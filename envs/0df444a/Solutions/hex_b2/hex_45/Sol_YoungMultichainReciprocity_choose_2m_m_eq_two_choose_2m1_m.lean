-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_2m_m_eq_two_choose_2m1_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:45:40.569603+00:00
-- url     : https://prove2.me/submissions/d614490b-3f84-405f-8176-ae17fe5bcdc3

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_fb.hex_a5.Thm_YoungMultichainReciprocity_choose_succ_mul

open YoungMultichainReciprocity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m) m = 2 * choose (2 * m - 1) (m - 1) := by
  have hm1 : (m - 1) + 1 = m := by omega
  have h2m : (2 * m - 1) + 1 = 2 * m := by omega
  have h := choose_succ_mul (2 * m - 1) (m - 1)
  rw [hm1, h2m] at h
  have h2 : m * choose (2 * m) m = m * (2 * choose (2 * m - 1) (m - 1)) := by
    calc
      m * choose (2 * m) m = (2 * m) * choose (2 * m - 1) (m - 1) := h
      _ = (m * 2) * choose (2 * m - 1) (m - 1) := by rw [Nat.mul_comm 2 m]
      _ = m * (2 * choose (2 * m - 1) (m - 1)) := Nat.mul_assoc _ _ _
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h2
