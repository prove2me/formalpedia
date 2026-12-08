-- Prove2me | solution 2 for N4Code.Y5LowCond_c3one_w5_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:08:13.512795+00:00
-- url     : https://prove2.me/submissions/aa4ffb97-a573-4163-9d95-76586af47b92

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (C : Code n) {w1 w5 w5' w6 : ℕ}
    (h1 : Y5LowCondC3one C w1 w5 w6) (h2 : Y5LowCondC3one C w1 w5' w6) :
    w5 = w5' := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
