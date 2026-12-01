-- Prove2me | solution 1 for HodgeChi.chi_n3_cerrada
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:40.165146+00:00
-- url     : https://prove2.me/submissions/bba98798-1df7-4f7d-812a-61674ed92d2e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℚ) :
    (1 - d) ^ 5 - 1 + 5 * d = (10 * d - 10 * d ^ 2 + 5 * d ^ 3 - d ^ 4) * d := by ring
end HodgeChi
