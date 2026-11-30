-- Prove2me | solution 1 for N4Code.row0_false_of_colVal_356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:45.185608+00:00
-- url     : https://prove2.me/submissions/4deba8b9-70d5-4c52-8ede-432682deebe2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {c : Column} (h : colVal c = 3 ∨ colVal c = 5 ∨ colVal c = 6) :
    c 0 = false := by
  rcases h with h3 | h5 | h6
  · simpa [col3] using congrFun ((colVal_eq_three_iff_col3 c).mp h3) 0
  · simpa [col5] using congrFun ((colVal_eq_five_iff_col5 c).mp h5) 0
  · simpa [col6] using congrFun ((colVal_eq_six_iff_col6 c).mp h6) 0
end N4Code
