-- Prove2me | solution 1 for Freiman.section14_all_states_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T13:13:23.658994+00:00
-- url     : https://prove2.me/submissions/a9989e8c-2fdf-43af-af7a-a2e9339d2518

import Theorems.hex_ea.hex_44.Thm_Freiman_section14_state_1_1_valid
import Theorems.hex_b1.hex_c5.Thm_Freiman_section14_state_1_2_valid
import Theorems.hex_c2.hex_25.Thm_Freiman_section14_state_1_3_valid
import Theorems.hex_76.hex_ab.Thm_Freiman_section14_state_1_31_valid
import Theorems.hex_78.hex_4f.Thm_Freiman_section14_state_2_1_valid
import Theorems.hex_f2.hex_97.Thm_Freiman_section14_state_2_2_valid
import Theorems.hex_8f.hex_27.Thm_Freiman_section14_state_2_3_valid
import Theorems.hex_d9.hex_2e.Thm_Freiman_section14_state_2_31_valid
import Theorems.hex_1c.hex_b0.Thm_Freiman_section14_state_3_1_valid
import Theorems.hex_57.hex_3a.Thm_Freiman_section14_state_3_2_valid
import Theorems.hex_c8.hex_85.Thm_Freiman_section14_state_3_3_valid
import Theorems.hex_c1.hex_a2.Thm_Freiman_section14_state_3_31_valid
import Theorems.hex_b7.hex_9d.Thm_Freiman_section14_state_31_1_valid
import Theorems.hex_0e.hex_79.Thm_Freiman_section14_state_31_2_valid
import Theorems.hex_78.hex_ad.Thm_Freiman_section14_state_31_3_valid
import Theorems.hex_06.hex_52.Thm_Freiman_section14_state_31_31_valid
import Definitions.hex_a2.hex_b4.Def_Freiman_section14Geometry
import Mathlib.Tactic.FinCases

open Freiman

theorem solution : ∀ i : Fin 16, section14StateValid section14Catalog (i.val+1) := by
  intro i
  fin_cases i
  · exact section14_state_1_1_valid
  · exact section14_state_1_2_valid
  · exact section14_state_1_3_valid
  · exact section14_state_1_31_valid
  · exact section14_state_2_1_valid
  · exact section14_state_2_2_valid
  · exact section14_state_2_3_valid
  · exact section14_state_2_31_valid
  · exact section14_state_3_1_valid
  · exact section14_state_3_2_valid
  · exact section14_state_3_3_valid
  · exact section14_state_3_31_valid
  · exact section14_state_31_1_valid
  · exact section14_state_31_2_valid
  · exact section14_state_31_3_valid
  · exact section14_state_31_31_valid
