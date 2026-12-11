-- Prove2me | solution 1 for Airr_9CEV3D.johnson_n_tr_eq_k_nk_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:54:36.541554+00:00
-- url     : https://prove2.me/submissions/2699457a-ecf1-4721-9537-7ec80b27c803

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_21.hex_aa.Thm_Airr_9CEV3D_binom_absorb

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * (n - k) * binom n k = n * johnsonTrans n k := by
  have ha := binom_absorb n k hk (by omega)
  unfold johnsonTrans
  calc
    k * (n - k) * binom n k
      = (n - k) * (k * binom n k) := by
          rw [Nat.mul_assoc, Nat.mul_comm (n - k) (binom n k), ← Nat.mul_assoc]
          exact Nat.mul_comm (k * binom n k) (n - k)
    _ = (n - k) * (n * binom (n - 1) (k - 1)) := by rw [ha]
    _ = n * ((n - k) * binom (n - 1) (k - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (n - k) n, Nat.mul_assoc]
