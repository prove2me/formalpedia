-- Prove2me | solution 1 for N4Code.col_of_count_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:56.714728+00:00
-- url     : https://prove2.me/submissions/171d29da-64e5-4987-b731-f769e2a1d872

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} (t0 : Fin n)
    (ht0 : C t0 = col0) (h1 : count C 0 = 1) :
    ∀ u : Fin n, C u = col0 → u = t0 := by
  have hcv0 : colVal (C t0) = 0 := by rw [ht0]; decide
  intro u hu
  have hcvu : colVal (C u) = 0 := by rw [hu]; decide
  exact colVal_unique_of_count_one (C := C) t0 hcv0 h1 u hcvu
end N4Code
