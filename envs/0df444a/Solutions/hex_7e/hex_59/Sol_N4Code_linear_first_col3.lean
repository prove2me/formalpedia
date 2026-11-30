-- Prove2me | solution 1 for N4Code.linear_first_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:21.629833+00:00
-- url     : https://prove2.me/submissions/cedd29ba-6f67-49f4-9247-cdc0ed78c5b5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : 0 < n3) :
    (⟨0, by omega⟩ : Fin (n3 + n5 + n6)) ∈ fiber (linearCode n3 n5 n6) 3 := by
  simp [fiber]
  change colVal (linearCode n3 n5 n6 ⟨0, by omega⟩) = 3
  simp [linearCode, hn3, colVal_col3]
end N4Code
