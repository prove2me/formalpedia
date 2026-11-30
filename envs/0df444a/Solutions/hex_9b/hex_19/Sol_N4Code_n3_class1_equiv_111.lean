-- Prove2me | solution 1 for N4Code.n3_class1_equiv_111
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:41.542096+00:00
-- url     : https://prove2.me/submissions/58a908e8-dbce-4490-a762-73beec3919cc

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (_h : ClassI C) (h1 : count C 1 = 3) :
    Equivalent C code111 := by
  have hall1 : ∀ t : Fin 3, C t = col1 := by
    intro t
    have htot1 : totalCounts C ({1} : Finset ℕ) = 3 := by
      unfold totalCounts
      simp
      omega
    have hm := colVal_mem_of_totalCounts C ({1} : Finset ℕ) htot1 t
    exact (colVal_eq_one_iff_col1 (C t)).mp (by simpa [Finset.mem_singleton] using hm)
  have heq : C = code111 := by
    ext t
    simp [code111, hall1 t]
  rw [heq]
  exact equivalent_refl code111
end N4Code
