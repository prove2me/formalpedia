-- Prove2me | solution 1 for TwistedTorusOddEven.thm2_chebB_coprime_q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:15:19.901101+00:00
-- url     : https://prove2.me/submissions/704c0c2d-780f-4828-9508-9cc510228c3b

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN
import Theorems.hex_f0.hex_df.Thm_TwistedTorusOddEven_thm2_pow2_chebSeq_mod_q

open TwistedTorusOddEven

theorem solution (p d : Int) (s : Nat)
    (hq : d ∣ (2 * p + 1)) (hb : d ∣ chebB p s) : d ∣ 1 := by
  have hbase : (2 * p + 1) ∣ (2 * (7 * p + 4) - 1) := ⟨7, by omega⟩
  have h1 : d ∣ ((2 : Int) ^ s * chebB p s - 1) :=
    Int.dvd_trans hq (thm2_pow2_chebSeq_mod_q p (7 * p + 4) hbase s)
  have h2 : d ∣ ((2 : Int) ^ s * chebB p s) := Int.dvd_mul_of_dvd_right hb
  have h3 : d ∣ (((2 : Int) ^ s * chebB p s) - ((2 : Int) ^ s * chebB p s - 1)) :=
    Int.dvd_sub h2 h1
  have h4 : ((2 : Int) ^ s * chebB p s) - ((2 : Int) ^ s * chebB p s - 1) = 1 := by omega
  rw [h4] at h3
  exact h3
