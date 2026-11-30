-- Prove2me | solution 1 for N4Code.count_replace_0_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:34.044111+00:00
-- url     : https://prove2.me/submissions/3f568203-b72b-4207-a7d1-67cb23983405

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (h0 : C t = col0)
    {i : ℕ} (hi0 : i ≠ 0) (his : i ≠ colVal s') : count (replaceColumn C t s') i = count C i := by
  exact count_replace_eq C t s' i
    (by rw [h0]; intro h; exact hi0 (h.symm.trans (by decide : colVal col0 = 0)))
    (by intro h; exact his h.symm)
end N4Code
