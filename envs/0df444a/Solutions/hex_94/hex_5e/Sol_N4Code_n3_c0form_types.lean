-- Prove2me | solution 1 for N4Code.n3_c0form_types
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:56.235409+00:00
-- url     : https://prove2.me/submissions/a43ca6cb-1d07-40f4-bc27-f27c621548c9

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C0 : Code 3} (h : C0form C0) (t : Fin 3) :
    colVal (C0 t) = 0 ∨ colVal (C0 t) = 5 ∨ colVal (C0 t) = 6 := by
  rcases h with ⟨hcnt, h5o, h6o⟩
  have htot : totalCounts C0 ({0, 5, 6} : Finset ℕ) = 3 := by
    unfold totalCounts
    simp [Finset.sum_insert]
    omega
  simpa [Finset.mem_insert, Finset.mem_singleton] using
    (colVal_mem_of_totalCounts C0 ({0, 5, 6} : Finset ℕ) htot t)
end N4Code
