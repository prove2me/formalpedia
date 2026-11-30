-- Prove2me | solution 1 for Freiman.lowerEarlyTerminal_parameter_laws
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:05:10.223721+00:00
-- url     : https://prove2.me/submissions/36844489-3541-472e-b4d7-fcfec72b3e1a

import Definitions.hex_1e.hex_92.Def_Freiman_lowerEarlyTerminalGeometry


import Theorems.hex_f4.hex_ff.Thm_Freiman_lowerEarlyTerminal_parameter_h7
import Theorems.hex_a4.hex_24.Thm_Freiman_lowerEarlyTerminal_parameter_h18
import Theorems.hex_4d.hex_37.Thm_Freiman_lowerEarlyTerminal_parameter_a9
import Theorems.hex_54.hex_15.Thm_Freiman_lowerEarlyTerminal_parameter_h27
import Theorems.hex_8d.hex_27.Thm_Freiman_lowerEarlyTerminal_parameter_h34
import Theorems.hex_21.hex_0e.Thm_Freiman_lowerEarlyTerminal_parameter_d40
import Theorems.hex_f7.hex_b1.Thm_Freiman_lowerEarlyTerminal_parameter_d46

open Freiman

theorem solution : LowerEarlyTerminalParameterLaws := by
  intro p
  exact ⟨lowerEarlyTerminal_parameter_h7 p, lowerEarlyTerminal_parameter_h18 p, lowerEarlyTerminal_parameter_a9 p, lowerEarlyTerminal_parameter_h27 p, lowerEarlyTerminal_parameter_h34 p, lowerEarlyTerminal_parameter_d40 p, lowerEarlyTerminal_parameter_d46 p⟩
