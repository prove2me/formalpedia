-- Prove2me | solution 1 for Freiman.lowerEarlyTerminal_domain_ready
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:05:39.185488+00:00
-- url     : https://prove2.me/submissions/522e5139-67fb-4116-85e2-9235250b8d85

import Definitions.hex_1e.hex_92.Def_Freiman_lowerEarlyTerminalGeometry


import Theorems.hex_c0.hex_c3.Thm_Freiman_lowerEarlyTerminal_domain_classes
import Theorems.hex_e4.hex_cb.Thm_Freiman_lowerEarlyTerminal_domain_context
import Theorems.hex_97.hex_38.Thm_Freiman_lowerEarlyTerminal_domain_rectangle
import Theorems.hex_ab.hex_5c.Thm_Freiman_lowerEarlyTerminal_domain_laws

open Freiman

theorem solution : LowerEarlyTerminalDomainLaws := by
  exact lowerEarlyTerminal_domain_laws lowerEarlyTerminal_domain_classes
    lowerEarlyTerminal_domain_context lowerEarlyTerminal_domain_rectangle
