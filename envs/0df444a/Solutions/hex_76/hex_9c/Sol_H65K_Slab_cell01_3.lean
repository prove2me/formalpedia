-- Prove2me | solution 3 for H65K.Slab.cell01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:09.814201+00:00
-- url     : https://prove2.me/submissions/a4e80505-ed65-496e-9103-3e1ce144e4f7

import Mathlib
import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.cellOK S 1 = true := by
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
