-- Prove2me | solution 3 for H65K.Edge.piece19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:13.822048+00:00
-- url     : https://prove2.me/submissions/1ceafbc0-6025-42a4-b34d-c3267fae5c7d

import Mathlib
import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 19 = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
