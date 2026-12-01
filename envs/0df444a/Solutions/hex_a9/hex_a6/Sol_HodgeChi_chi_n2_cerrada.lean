-- Prove2me | solution 1 for HodgeChi.chi_n2_cerrada
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:33.449357+00:00
-- url     : https://prove2.me/submissions/e742e75f-9ca9-4274-94ad-e561290adb07

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℚ) :
    (1 - d) ^ 4 - 1 + 4 * d = (d ^ 3 - 4 * d ^ 2 + 6 * d) * d := by ring
end HodgeChi
