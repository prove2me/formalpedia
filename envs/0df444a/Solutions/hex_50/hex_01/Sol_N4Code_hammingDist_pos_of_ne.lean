-- Prove2me | solution 1 for N4Code.hammingDist_pos_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:32.679847+00:00
-- url     : https://prove2.me/submissions/184304b2-3204-4c20-ae6d-156ab01dc1dd

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_fe.hex_43.Thm_N4Code_hammingDist_eq_zero_iff


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} {x y : Word n} (h : x ≠ y) : 1 ≤ hammingDist x y := by
  have hne : hammingDist x y ≠ 0 := fun h0 => h ((hammingDist_eq_zero_iff x y).mp h0)
  omega
end N4Code
