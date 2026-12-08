-- Prove2me | solution 1 for Airr_9Q3TDC.thm3_uniform_wv16_vs_1link_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:58:07.052211+00:00
-- url     : https://prove2.me/submissions/e663e7ac-24cd-4cf6-9cb8-f08b3527a08d

import Theorems.hex_1e.hex_70.Thm_Airr_9Q3TDC_lt_of_add_succ_z

open Airr_9Q3TDC

theorem solution :
    9323 < 10000 ∧ 10000 < 11570 ∧
    8938 < 10000 ∧ 10000 < 11257 ∧
    8936 < 10000 ∧ 10000 < 11227 ∧
    8703 < 10000 ∧ 10000 < 10844 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 676) rfl
  · exact lt_of_add_succ_z (k := 1569) rfl
  · exact lt_of_add_succ_z (k := 1061) rfl
  · exact lt_of_add_succ_z (k := 1256) rfl
  · exact lt_of_add_succ_z (k := 1063) rfl
  · exact lt_of_add_succ_z (k := 1226) rfl
  · exact lt_of_add_succ_z (k := 1296) rfl
  · exact lt_of_add_succ_z (k := 843) rfl
