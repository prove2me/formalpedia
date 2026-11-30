-- Prove2me | solution 1 for N4Code.hmaps_swap13_0_to_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:38.648713+00:00
-- url     : https://prove2.me/submissions/ae39608a-6250-43ba-8d38-e541790fcd11

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap13 (colOfNat v)) = 0 ↔ v = 0 := by
  simp [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h1 | h2 | h3 | h4 | h5 | h6 | h7 <;> subst v <;> decide
end N4Code
