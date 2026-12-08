-- Prove2me | solution 1 for Airr_83ZS62.thm3_subfactorials_and_bucket_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:38:29.762077+00:00
-- url     : https://prove2.me/submissions/1a0b1df9-6351-4433-82b3-3714fc88f121

import Theorems.hex_2e.hex_ad.Thm_Airr_83ZS62_lt_of_add_succ_z

open Airr_83ZS62

theorem solution :
    (4 * 2 + 1 = 9) ∧ (6 * 44 + 1 = 265) ∧ (8 * 1854 + 1 = 14833) ∧
    (1211 < 2379) ∧ (2965 < 3059) ∧ (20 = 4 + 8 + 3 + 5) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
  · exact lt_of_add_succ_z (k := 1167) rfl
  · exact lt_of_add_succ_z (k := 93) rfl
