-- Prove2me | solution 1 for Freiman.lowerEarlyTerminal_terminal_ready
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:06:10.989758+00:00
-- url     : https://prove2.me/submissions/574432b8-d2ba-4d49-86d8-e1cb51f1dee0

import Definitions.hex_1e.hex_92.Def_Freiman_lowerEarlyTerminalGeometry


import Theorems.hex_94.hex_71.Thm_Freiman_lowerEarlyTerminal_parameter_laws
import Theorems.hex_83.hex_c4.Thm_Freiman_lowerEarlyTerminal_domain_ready
import Theorems.hex_17.hex_ff.Thm_Freiman_lowerHistory_width_threshold
import Theorems.hex_09.hex_76.Thm_Freiman_lowerEarlyTerminal_terminal_applicability
import Theorems.hex_f5.hex_0e.Thm_Freiman_lowerEarlyTerminal_required_sound
import Theorems.hex_cb.hex_69.Thm_Freiman_lowerEarlyTerminal_all_terminal_finite
import Theorems.hex_0c.hex_e2.Thm_Freiman_lowerEarlyTerminal_all_terminal_requirements
import Theorems.hex_af.hex_fd.Thm_Freiman_lowerEarlyTerminal_terminal_geometry

open Freiman

theorem solution (t : ℝ) (p : LowerPair) (hs : lowerState t p) (hd : lowerEarlyDomain p)
    (h27 : ¬ lowerA p 27) (h34 : ¬ lowerA p 34) (i : Fin 3)
    (he : lowerEnds (lowerNormalize p).1 (lowerEarlyTerminalTerminalCatalog i).leftContext) :
    lowerEarlyTerminalListGeometry p (lowerEarlyTerminalTerminal (lowerEarlyTerminalPrimary p)) := by
  have hi := lowerEarlyTerminal_terminal_applicability lowerEarlyTerminal_parameter_laws
    lowerEarlyTerminal_domain_ready lowerHistory_width_threshold t p hs hd h27 h34 i he
  exact lowerEarlyTerminal_terminal_geometry (lowerEarlyTerminalTerminalCatalog i) t p hs hd h27 h34
    (lowerEarlyTerminal_required_sound _ p 2 hi.1 hi.2.1
      (lowerEarlyTerminal_all_terminal_finite i) (lowerEarlyTerminal_all_terminal_requirements i)) hi.2.2
