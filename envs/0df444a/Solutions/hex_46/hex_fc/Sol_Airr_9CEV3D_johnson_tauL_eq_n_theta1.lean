-- Prove2me | solution 1 for Airr_9CEV3D.johnson_tauL_eq_n_theta1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:54:19.911842+00:00
-- url     : https://prove2.me/submissions/e7a2aec4-446c-4957-9dd1-7f72e8d7f78a

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_21.hex_aa.Thm_Airr_9CEV3D_binom_absorb
import Theorems.hex_c1.hex_98.Thm_Airr_9CEV3D_johnson_trans_alt

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    johnsonTrans n k + johnsonAbsTheta1 n k = n * johnsonAbsTheta1 n k := by
  have ht := johnson_trans_alt n k hk hkn
  have ha := binom_absorb (n - 1) k hk hkn
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at ha
  rw [ht, ha]
  unfold johnsonAbsTheta1
  have hsum : (n - 1) * binom (n - 2) (k - 1) + binom (n - 2) (k - 1) =
      ((n - 1) + 1) * binom (n - 2) (k - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hsum]
  have hn1 : (n - 1) + 1 = n := by omega
  rw [hn1]
