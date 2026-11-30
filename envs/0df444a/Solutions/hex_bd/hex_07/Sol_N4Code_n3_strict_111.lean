-- Prove2me | solution 1 for N4Code.n3_strict_111
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:15.104689+00:00
-- url     : https://prove2.me/submissions/221c5359-8b11-4e00-a3c8-c3150dee1040

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_7c.hex_6b.Thm_N4Code_universalStrictBetter_of_rows_subset


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : UniversalStrictBetter code113 code111 := by
  have hsup : ∀ j : Fin 4, ∃ j' : Fin 4, row code111 j = row code113 j' := by
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
  have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row code111 j ≠ row code113 j' := by
    refine ⟨2, ?_⟩
    intro j
    fin_cases j <;> decide
  exact universalStrictBetter_of_rows_subset code111 code113 hsup hnew
end N4Code
