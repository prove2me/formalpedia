-- Prove2me | solution 1 for N4Code.n3_strict_115
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:14.844104+00:00
-- url     : https://prove2.me/submissions/f23eead9-365f-47d4-b565-0779ebda970e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_45.hex_4d.Thm_N4Code_universalStrictBetter_of_dCode_le_lt

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : UniversalStrictBetter code335 code115 :=
  universalStrictBetter_of_dCode_le_lt code115 code335 (by decide) (by decide)
end N4Code
