-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:46.81979+00:00
-- url     : https://prove2.me/submissions/35a57080-d6bc-499c-972e-af5158644610

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_5`

Title: Linear-exponent Bailey companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.5, p. 65, eq. (3.4.8).
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_5.statement_of_chapterDomain`. rnote proves leftSeries q = psi(-q^3) / phiNeg q on norm q < 1.
Difference: Summability of the series term is not exported; it follows from Entry_3_4_1.firstTerm_summable at a = q through firstTerm_specialization.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ (n)))) ∧
    (∑' n : ℕ, (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ (n)))) =
      ((thetaPsi (-(q ^ (3)))) / (thetaPhi (-q))) := by
  exact ⟨term_summable q hq, entry_3_4_5_eq q hq⟩
