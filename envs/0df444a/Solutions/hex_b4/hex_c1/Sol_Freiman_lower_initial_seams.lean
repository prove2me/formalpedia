-- Prove2me | solution 1 for Freiman.lower_initial_seams
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T12:55:37.952422+00:00
-- url     : https://prove2.me/submissions/74fa951f-1a15-491c-bce9-28adb08ba4e5

import Theorems.hex_9e.hex_a5.Thm_Freiman_lower_initial_seam_A
import Theorems.hex_6e.hex_77.Thm_Freiman_lower_initial_seam_C
import Theorems.hex_71.hex_c3.Thm_Freiman_lower_initial_seam_B18
import Theorems.hex_88.hex_b2.Thm_Freiman_lower_initial_seam_B19
import Theorems.hex_da.hex_d9.Thm_Freiman_lower_initial_seam_n13
import Theorems.hex_80.hex_ba.Thm_Freiman_lower_initial_seam_n14
import Theorems.hex_bc.hex_aa.Thm_Freiman_lower_initial_seam_aux
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem solution : lowerInitialSeams := by
  exact ⟨lower_initial_seam_A, lower_initial_seam_C, lower_initial_seam_B18, lower_initial_seam_B19, lower_initial_seam_n13, lower_initial_seam_n14, lower_initial_seam_aux⟩
