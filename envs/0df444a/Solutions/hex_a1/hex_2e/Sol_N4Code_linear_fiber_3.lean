-- Prove2me | solution 1 for N4Code.linear_fiber_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:22.248807+00:00
-- url     : https://prove2.me/submissions/a62630fa-0647-4018-84ab-e8ac3a88f672

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} :
    fiber (linearCode n3 n5 n6) 3 =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter (fun t => t.val < n3) := by
  ext t
  have hiff : colVal (linearCode n3 n5 n6 t) = 3 ↔ t.val < n3 := by
    by_cases h1 : t.val < n3
    · constructor <;> intro h
      · exact h1
      · simp [linearCode, h1, colVal_col3]
    · by_cases h5 : t.val < n3 + n5
      · constructor <;> intro h
        · have hc : colVal (linearCode n3 n5 n6 t) = 5 := by
            simp [linearCode, h1, h5, colVal_col5]
          rw [hc] at h
          norm_num at h
        · exact False.elim (h1 h)
      · constructor <;> intro h
        · have hc : colVal (linearCode n3 n5 n6 t) = 6 := by
            simp [linearCode, h1, h5, colVal_col6]
          rw [hc] at h
          norm_num at h
        · exact False.elim (h1 h)
  simpa [fiber]
end N4Code
