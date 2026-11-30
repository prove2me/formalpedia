-- Prove2me | solution 1 for N4Code.rho26_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:03.617742+00:00
-- url     : https://prove2.me/submissions/5600dae1-5819-464a-bbc0-da56859b35fa

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : rowPermute rho26 col6 = col3 := by decide
end N4Code
