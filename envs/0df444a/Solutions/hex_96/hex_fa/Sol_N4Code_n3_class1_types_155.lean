-- Prove2me | solution 1 for N4Code.n3_class1_types_155
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:33.718021+00:00
-- url     : https://prove2.me/submissions/b21c1f45-2926-4467-92fc-dc94a94993ff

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
theorem _root_.solution (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h5 : count C 5 = 2) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 := by
  have hsum : count C 1 + count C 3 + count C 5 + count C 6 = 3 := by
    rcases h with ⟨hodd1, hpar, htot⟩
    unfold totalCounts at htot
    simp [Finset.sum_insert] at htot
    omega
  intro t
  have htot15 : totalCounts C ({1, 5} : Finset ℕ) = 3 := by
    unfold totalCounts
    simp [Finset.sum_insert]
    omega
  simpa [Finset.mem_insert, Finset.mem_singleton] using
    (colVal_mem_of_totalCounts C ({1, 5} : Finset ℕ) htot15 t)
end N4Code
