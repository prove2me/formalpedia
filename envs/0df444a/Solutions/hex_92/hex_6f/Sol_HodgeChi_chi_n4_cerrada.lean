-- Prove2me | solution 1 for HodgeChi.chi_n4_cerrada
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:51.019187+00:00
-- url     : https://prove2.me/submissions/d4ec5109-472f-45f8-9311-ed4e7064f1ea

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℚ) :
    (1 - d) ^ 6 - 1 + 6 * d =
      (15 * d - 20 * d ^ 2 + 15 * d ^ 3 - 6 * d ^ 4 + d ^ 5) * d := by ring
end HodgeChi
