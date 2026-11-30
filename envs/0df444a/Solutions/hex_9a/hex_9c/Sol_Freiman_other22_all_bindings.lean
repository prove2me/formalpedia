-- Prove2me | solution 1 for Freiman.other22_all_bindings
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T13:07:41.210468+00:00
-- url     : https://prove2.me/submissions/cb1a30dc-bc23-4988-b22d-e40c6d24fe07

import Definitions.hex_5d.hex_c1.Def_Freiman_other22Verification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Theorems.hex_af.hex_a0.Thm_Freiman_other22_binding_context_1
import Theorems.hex_45.hex_bd.Thm_Freiman_other22_binding_context_2
import Theorems.hex_42.hex_ed.Thm_Freiman_other22_binding_context_3
import Theorems.hex_90.hex_fd.Thm_Freiman_other22_binding_context_4
import Theorems.hex_64.hex_8f.Thm_Freiman_other22_binding_context_5
import Theorems.hex_44.hex_65.Thm_Freiman_other22_binding_context_6

open Freiman

theorem solution :
    other22AllBindings := by
  intro k
  fin_cases k
  · exact other22_binding_context_1
  · exact other22_binding_context_2
  · exact other22_binding_context_3
  · exact other22_binding_context_4
  · exact other22_binding_context_5
  · exact other22_binding_context_6

