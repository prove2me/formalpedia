-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_4_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:57:38.320329+00:00
-- url     : https://prove2.me/submissions/fd088004-4d1f-4e35-864f-98089b2f67f6

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_e6.hex_fb.Def_RNotes_P2M_PartII_entry_3_5_4_b_aux
import Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_4_b`

Title: Modulus-seven theta representation 4b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.4, p. 71, eq. (3.5.13).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_4.secondStatement_proof`. rnote proves the second statement on norm q < 1; the node's statement is the composition with the first statement (firstStatement_proof then secondStatement_proof).
Difference: The node's identity is a composite of both rnote statements, so two theorems must be chained.
Difference: Summability of the source terms is not exported.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) =
      (((qPochInf (q ^ (7)) (q ^ (7))) * (ramanujanTheta (-(q ^ (2))) (-(q ^ (5))))) / ((qPochInf (q ^ (2)) (q ^ (2))) * (ramanujanTheta (q ^ (1)) (q ^ (6))))) := by
  exact ⟨source_summable_354 q hq, by simpa using identity_354b q hq⟩
