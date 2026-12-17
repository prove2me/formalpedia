-- Prove2me | solution 1 for MmsApsXos.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:57:38.014745+00:00
-- url     : https://prove2.me/submissions/41f9b04a-bbfe-4332-a730-ceca804d2d8e

import Theorems.hex_76.hex_2a.Thm_MmsApsXos_uniform_gap_69_250

theorem solution (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (v : Finset (Fin m) → ℝ)
    (hv : DSICHardRev.IsXOS v) (hmms : 0 < LittleCharity.MMS.mms v n Finset.univ) :
    AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v Finset.univ <
      40 / 11 * LittleCharity.MMS.mms v n Finset.univ := by
  have h := MmsApsXos.uniform_gap_69_250 hn v hv
  linarith
