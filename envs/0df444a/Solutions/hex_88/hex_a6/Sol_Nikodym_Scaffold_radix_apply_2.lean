-- Prove2me | solution 2 for Nikodym.Scaffold.radix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:30.750484+00:00
-- url     : https://prove2.me/submissions/9eadfb90-cb48-4b38-a05c-36614fa70ea9

import Mathlib
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}
theorem solution (i : Fin k) : radix n q k i = Params.Q n q (i.val + 1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold radix; try unfold Params.Q; try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
