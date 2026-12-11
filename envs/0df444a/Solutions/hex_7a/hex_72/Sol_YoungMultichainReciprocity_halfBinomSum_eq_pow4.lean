-- Prove2me | solution 1 for YoungMultichainReciprocity.halfBinomSum_eq_pow4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:46:48.004496+00:00
-- url     : https://prove2.me/submissions/03abfd1b-7144-4a0c-8e23-b52d19c45e44

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_ae.hex_87.Thm_YoungMultichainReciprocity_choose_2m1_m_eq_m1
import Theorems.hex_b2.hex_45.Thm_YoungMultichainReciprocity_choose_2m_m_eq_two_choose_2m1_m
import Theorems.hex_38.hex_d6.Thm_YoungMultichainReciprocity_halfBinomSum_eq_shiftSum
import Theorems.hex_3a.hex_65.Thm_YoungMultichainReciprocity_shiftSum_pascal_identity

open YoungMultichainReciprocity

theorem solution : ∀ m : Nat, 1 ≤ m → halfBinomSum m = 4 ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      have hk1 : 1 ≤ r + 1 := by omega
      have hih : halfBinomSum (r + 1) = 4 ^ r := ih hk1
      have h1 := halfBinomSum_eq_shiftSum (r + 1)
      have h2 := shiftSum_pascal_identity (r + 1) hk1 (r + 1) (Nat.le_refl _)
      -- At t = r + 1:
      -- 2 * shiftSumAux (r+1) (r+2) = 4 * halfBinomSum (r+1) + 2 * C(2r + 1, r + 1) * 1 + shiftSumAux (r+1) (r+1)
      -- And shiftSumAux (r+1) (r+2) = shiftSumAux (r+1) (r+1) + C(2r + 2, r + 1) * 1!
      have hlast : shiftSumAux (r + 1) (r + 1 + 1)
          = shiftSumAux (r + 1) (r + 1) + choose (2 * (r + 1)) (r + 1) := by
        change shiftSumAux (r + 1) (r + 1) + choose ((r + 1) + (r + 1)) (r + 1) * 2 ^ ((r + 1) - (r + 1)) = _
        have ha : (r + 1) + (r + 1) = 2 * (r + 1) := by omega
        have hb : (r + 1) - (r + 1) = 0 := by omega
        rw [ha, hb]
        simp
      have hcancel : 2 * choose ((r + 1) - 1 + (r + 1)) (r + 1) = choose (2 * (r + 1)) (r + 1) := by
        have ha : (r + 1) - 1 + (r + 1) = 2 * (r + 1) - 1 := by omega
        rw [ha, choose_2m1_m_eq_m1 (r + 1) hk1, ← choose_2m_m_eq_two_choose_2m1_m (r + 1) hk1]
      have hsub0 : (r + 1) - (r + 1) = 0 := by omega
      rw [hsub0] at h2
      simp only [Nat.pow_zero, Nat.mul_one] at h2
      rw [hcancel] at h2
      have hpow4 : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub1 : (r + 1) + 1 - 1 = r + 1 := by omega
      rw [hsub1, hpow4, h1]
      change halfBinomSumAux (r + 1) (r + 1) = 4 ^ r at hih
      rw [hih, hlast] at h2
      rw [hlast]
      omega
