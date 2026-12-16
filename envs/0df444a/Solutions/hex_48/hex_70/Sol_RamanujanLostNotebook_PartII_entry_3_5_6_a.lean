-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_6_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:58:18.276054+00:00
-- url     : https://prove2.me/submissions/3516dc5f-8094-4509-a0db-04b82d9a79f7

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_4f.hex_d8.Def_RNotes_P2M_PartII_entry_3_5_6_a_aux
import Definitions.hex_fe.hex_e5.Def_RNotes_PartII_Chapter03_Entry_3_5_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_6_a`

Title: Modulus-seven theta representation 6a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.6, p. 73, eq. (3.5.17).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_6.firstStatement_proof`. rnote proves sourceSeries q = thetaQuotient q on norm q < 1; the source term (-1)^n q^(n^2+2n) / ((q^4;q^4)_n (-q;q^2)_(n+1)) and theta numerator theta(q^5,q^16) - q theta(q^2,q^19) match the node.
Difference: Summability of the source terms is not exported by this module.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) =
      (((ramanujanTheta (q ^ (5)) (q ^ (16))) - ((q ^ (1)) * (ramanujanTheta (q ^ (2)) (q ^ (19))))) / (qPochInf (q ^ (2)) (q ^ (2)))) := by
  exact ⟨source_summable_356 q hq, by simpa using identity_356 q hq⟩
