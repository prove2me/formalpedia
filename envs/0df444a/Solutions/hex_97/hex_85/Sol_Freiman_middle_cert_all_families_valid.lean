-- Prove2me | solution 1 for Freiman.middle_cert_all_families_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:18:35.276194+00:00
-- url     : https://prove2.me/submissions/5f9bf80f-ed05-4095-ae0f-6137d08e11c2

import Theorems.hex_0a.hex_d9.Thm_Freiman_middle_cert_family_mixed_A_valid
import Theorems.hex_35.hex_85.Thm_Freiman_middle_cert_family_mixed_B_valid
import Theorems.hex_56.hex_68.Thm_Freiman_middle_cert_family_mixed_C_valid
import Theorems.hex_59.hex_05.Thm_Freiman_middle_cert_family_equal_I_short_valid
import Theorems.hex_93.hex_73.Thm_Freiman_middle_cert_family_equal_I_J_valid
import Theorems.hex_9f.hex_c0.Thm_Freiman_middle_cert_family_equal_II_a_valid
import Theorems.hex_bd.hex_f5.Thm_Freiman_middle_cert_family_equal_II_b_normal_valid
import Theorems.hex_fd.hex_61.Thm_Freiman_middle_cert_family_equal_II_b_short_valid
import Theorems.hex_03.hex_d8.Thm_Freiman_middle_cert_family_equal_II_b_J_valid
import Theorems.hex_28.hex_07.Thm_Freiman_middle_cert_family_uniform_equal_valid
import Theorems.hex_ae.hex_e4.Thm_Freiman_middle_cert_family_uniform_mixed_valid
import Definitions.hex_47.hex_f6.Def_Freiman_middleCertData
import Mathlib.Tactic.FinCases

open Freiman

theorem solution :
    ∀ f : Fin 11, middleCertFamilyValid middleCertData f.val := by
  intro f
  fin_cases f
  · exact middle_cert_family_mixed_A_valid
  · exact middle_cert_family_mixed_B_valid
  · exact middle_cert_family_mixed_C_valid
  · exact middle_cert_family_equal_I_short_valid
  · exact middle_cert_family_equal_I_J_valid
  · exact middle_cert_family_equal_II_a_valid
  · exact middle_cert_family_equal_II_b_normal_valid
  · exact middle_cert_family_equal_II_b_short_valid
  · exact middle_cert_family_equal_II_b_J_valid
  · exact middle_cert_family_uniform_equal_valid
  · exact middle_cert_family_uniform_mixed_valid
