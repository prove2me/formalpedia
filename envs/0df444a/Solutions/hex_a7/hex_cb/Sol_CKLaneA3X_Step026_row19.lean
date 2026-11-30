-- Prove2me | solution 1 for CKLaneA3X.Step026.row19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-25T01:28:51.049546+00:00
-- url     : https://prove2.me/submissions/3756b584-02b6-406f-8bdb-6ba117cca691

import Theorems.hex_07.hex_16.Thm_CKLaneA3X_Step026_row19_of_blocks
import Theorems.hex_d7.hex_70.Thm_CKLaneA3X_Step026_row19_slots0_1
import Theorems.hex_fa.hex_52.Thm_CKLaneA3X_Step026_row19_slots2_3
import Theorems.hex_a8.hex_61.Thm_CKLaneA3X_Step026_row19_slots4_5
import Theorems.hex_43.hex_03.Thm_CKLaneA3X_Step026_row19_slots6_7
import Theorems.hex_be.hex_c7.Thm_CKLaneA3X_Step026_row19_slots8_9
import Theorems.hex_8c.hex_a7.Thm_CKLaneA3X_Step026_row19_slots10_11
import Theorems.hex_7b.hex_7e.Thm_CKLaneA3X_Step026_row19_slots12_13
import Theorems.hex_aa.hex_82.Thm_CKLaneA3X_Step026_row19_slots14_15
import Theorems.hex_e4.hex_68.Thm_CKLaneA3X_Step026_row19_slots16_17
import Theorems.hex_04.hex_48.Thm_CKLaneA3X_Step026_row19_slots18_19
import Theorems.hex_db.hex_71.Thm_CKLaneA3X_Step026_row19_slots20_21
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_92.hex_5d.Def_A3X_Step026_data

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open CKLaneA3X

theorem solution : (TPoly.mulT D_m.P D_inner.P 24).getD 19 [] = D_mInner.P.getD 19 [] := by
  apply CKLaneA3X.Step026.row19_of_blocks
  intro i
  fin_cases i
  · exact CKLaneA3X.Step026.row19_slots0_1 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots0_1 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots2_3 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots2_3 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots4_5 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots4_5 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots6_7 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots6_7 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots8_9 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots8_9 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots10_11 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots10_11 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots12_13 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots12_13 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots14_15 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots14_15 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots16_17 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots16_17 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots18_19 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots18_19 ⟨1, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots20_21 ⟨0, by decide⟩
  · exact CKLaneA3X.Step026.row19_slots20_21 ⟨1, by decide⟩
