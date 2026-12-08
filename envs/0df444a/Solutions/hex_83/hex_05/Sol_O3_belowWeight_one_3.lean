-- Prove2me | solution 3 for O3.belowWeight_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:50.393167+00:00
-- url     : https://prove2.me/submissions/0cec1412-73f0-40b5-8bf5-508d907083b5

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3
theorem solution (M tau : ℝ) :
    belowWeight M tau 1 = 1 / M := by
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
  | (try unfold belowWeight; try unfold tau; first | rfl | simp_all | ring | omega | grind | aesop)
