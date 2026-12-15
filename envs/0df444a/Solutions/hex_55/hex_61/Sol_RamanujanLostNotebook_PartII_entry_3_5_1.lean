-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:50.977877+00:00
-- url     : https://prove2.me/submissions/118f8ee5-b12d-4c05-9896-090f42a8a76f

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_2c.hex_48.Def_RNotes_PartII_Chapter03_Entry_3_5_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_1`

Title: First Rogers–Ramanujan quintuple specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.1, p. 68, eq. (3.5.1).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_1.statement_of_chapterDomain`. rnote proves (q^2;q^2)_infinity times the Rogers-Ramanujan-type series equals the bilateral theta-type series on norm q < 1, with integer exponents firstExponent and secondExponent.
Difference: No summability lemmas are exported for the series or the bilateral sum; bilateral summability follows from thetaSummable_of_norm_mul_lt_one as in the proof of Entry 3.5.2 (rightSeries_eq_thetaSum).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n^2)) / (qPoch q q (n)))) ∧
    Summable (fun z : ℤ => (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+2*z)) + (q ^ (15*z^2+8*z+1))))) ∧
    ((qPochInf (q ^ (2)) (q ^ (2))) * (∑' n : ℕ, ((q ^ (n^2)) / (qPoch q q (n))))) =
      (∑' z : ℤ, (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+2*z)) + (q ^ (15*z^2+8*z+1))))) := by
  exact ⟨left_summable_351 q hq, right_summable_351 q hq, entry_3_5_1_eq q hq⟩
