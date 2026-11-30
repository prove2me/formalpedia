-- Prove2me | solution 1 for N4Code.col0_of_colVal_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:27.375896+00:00
-- url     : https://prove2.me/submissions/4bfb6500-3275-4cad-9cac-fafa5f765391

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {c : Column} (h : colVal c = 0) : c = col0 :=
  (colVal_eq_zero_iff_col0 c).mp h
end N4Code
