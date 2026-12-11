-- Prove2me | solution 1 for YoungMultichainReciprocity.k2_parity_pole_universal_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:48:07.056288+00:00
-- url     : https://prove2.me/submissions/f5952229-7798-4390-8fa2-6a606f13968e

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_ae.hex_87.Thm_YoungMultichainReciprocity_choose_2m1_m_eq_m1
import Theorems.hex_b2.hex_45.Thm_YoungMultichainReciprocity_choose_2m_m_eq_two_choose_2m1_m
import Theorems.hex_fb.hex_a5.Thm_YoungMultichainReciprocity_choose_succ_mul

open YoungMultichainReciprocity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    2 * (2 * m - 1) * choose (2 * m - 2) (m - 1) = m * choose (2 * m) m := by
  cases m with
  | zero => omega
  | succ r =>
    have h2m : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have h2m2 : 2 * (r + 1) - 2 = 2 * r := by omega
    have hm1 : (r + 1) - 1 = r := by omega
    rw [h2m, h2m2, hm1]
    -- Use choose_2m_m_eq_two_choose_2m1_m: C(2r+2, r+1) = 2 * C(2r+1, r)
    have hstep1 := choose_2m_m_eq_two_choose_2m1_m (r + 1) (by omega)
    have hsub1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hsub2 : (r + 1) - 1 = r := by omega
    rw [hsub1, hsub2] at hstep1
    -- And (r + 1) * C(2r + 1, r + 1) = (2r + 1) * C(2r, r) by choose_succ_mul (2r) r!
    have hstep2 := choose_succ_mul (2 * r) r
    -- And C(2r + 1, r + 1) = C(2r + 1, r) by choose_2m1_m_eq_m1!
    have hsym := choose_2m1_m_eq_m1 (r + 1) (by omega)
    rw [hsub1, hsub2] at hsym
    rw [hsym] at hstep2
    calc
      2 * (2 * r + 1) * choose (2 * r) r
        = 2 * ((2 * r + 1) * choose (2 * r) r) := Nat.mul_assoc _ _ _
      _ = 2 * ((r + 1) * choose (2 * r + 1) r) := by rw [← hstep2]
      _ = (r + 1) * (2 * choose (2 * r + 1) r) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (r + 1), Nat.mul_assoc]
      _ = (r + 1) * choose (2 * (r + 1)) (r + 1) := by rw [← hstep1]
