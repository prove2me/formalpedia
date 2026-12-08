-- Prove2me | solution 1 for Airr_8S8VR8.thm5_seven_action_su3_v24_ranking
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:30:44.722002+00:00
-- url     : https://prove2.me/submissions/5ed8f516-73c6-46a0-8968-47664780049f

import Theorems.hex_ae.hex_56.Thm_Airr_8S8VR8_lt_of_add_succ_z

open Airr_8S8VR8

theorem solution :
    6484 < 8401 ∧ 8401 < 8533 ∧ 8533 < 8967 ∧ 8967 < 9596 ∧ 9596 < 14694 ∧ 14694 < 15259 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 1916) rfl
  · exact lt_of_add_succ_z (k := 131) rfl
  · exact lt_of_add_succ_z (k := 433) rfl
  · exact lt_of_add_succ_z (k := 628) rfl
  · exact lt_of_add_succ_z (k := 5097) rfl
  · exact lt_of_add_succ_z (k := 564) rfl
