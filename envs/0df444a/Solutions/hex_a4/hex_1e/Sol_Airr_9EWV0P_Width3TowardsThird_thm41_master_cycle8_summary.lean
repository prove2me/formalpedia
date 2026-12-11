-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm41_master_cycle8_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:33:40.032403+00:00
-- url     : https://prove2.me/submissions/d47dcb67-abd1-4032-947b-340e9fe596f8

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P
import Theorems.hex_b1.hex_f3.Thm_Airr_9EWV0P_Width3TowardsThird_thm01_31_100_shatters_c7_deg9
import Theorems.hex_88.hex_86.Thm_Airr_9EWV0P_Width3TowardsThird_thm08_strict_milestone_chain
import Theorems.hex_2f.hex_d1.Thm_Airr_9EWV0P_Width3TowardsThird_thm09_s7_rc_ge_4_exact_third_identity
import Theorems.hex_55.hex_79.Thm_Airr_9EWV0P_Width3TowardsThird_thm13_rchain_r_ge_4_exact_third
import Theorems.hex_76.hex_58.Thm_Airr_9EWV0P_Width3TowardsThird_thm15_s1_book_exact_third

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution :
    dC7Deg9Hi < d31 ∧
    d31 < d32 ∧
    d32 < dThird ∧
    (∀ q : Int, 0 ≤ q → 3 * q ≤ 1 → 0 ≤ q * (5 - 3 * q)) ∧
    (∀ r : Int, 4 ≤ r → 4 * (2 * r + 1) ≤ 9 * r) ∧
    (∀ (S x y z v1 w1 qbc t d : Int),
      x + y + z = S → v1 + qbc ≤ y → w1 + qbc = z → t ≤ qbc →
      y + qbc ≤ d → x - v1 + w1 - 2 * t ≤ d → S ≤ 3 * d) :=
  ⟨thm01_31_100_shatters_c7_deg9,
   thm08_strict_milestone_chain.2.2.2.2.2.2.1,
   thm08_strict_milestone_chain.2.2.2.2.2.2.2,
   thm09_s7_rc_ge_4_exact_third_identity,
   thm13_rchain_r_ge_4_exact_third,
   thm15_s1_book_exact_third⟩
