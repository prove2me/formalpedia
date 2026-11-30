-- Prove2me | solution 1 for N4Code.isLinear_replace_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:33.353209+00:00
-- url     : https://prove2.me/submissions/305dbf5f-7d9a-487f-aa7f-a9be5470cb6f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_df.hex_c9.Thm_N4Code_count_replace_0_ge

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (hlin : IsLinear C) (t : Fin n) (h0 : C t = col0)
    (s' : Column) (hs' : colVal s' = 3 ∨ colVal s' = 5 ∨ colVal s' = 6) :
    IsLinear (replaceColumn C t s') := by
  constructor
  · intro u
    by_cases hu : u = t
    · subst u
      simp [replaceColumn, hs']
    · simp [replaceColumn, hu]
      exact hlin.1 u
  · rcases hlin.2 with h35 | h36 | h56
    · left
      constructor
      · exact count_replace_0_ge C t h0 s' 3 (by omega) h35.1
      · exact count_replace_0_ge C t h0 s' 5 (by omega) h35.2
    · right; left
      constructor
      · exact count_replace_0_ge C t h0 s' 3 (by omega) h36.1
      · exact count_replace_0_ge C t h0 s' 6 (by omega) h36.2
    · right; right
      constructor
      · exact count_replace_0_ge C t h0 s' 5 (by omega) h56.1
      · exact count_replace_0_ge C t h0 s' 6 (by omega) h56.2
end N4Code
