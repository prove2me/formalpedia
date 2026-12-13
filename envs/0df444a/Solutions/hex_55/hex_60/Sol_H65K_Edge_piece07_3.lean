-- Prove2me | solution 3 for H65K.Edge.piece07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:11.689062+00:00
-- url     : https://prove2.me/submissions/82d7bdd7-66e7-478e-8641-78a6d2a55f51

import Mathlib
import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 7 = true := by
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
