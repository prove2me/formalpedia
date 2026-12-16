-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_6_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:58:33.213602+00:00
-- url     : https://prove2.me/submissions/2299d5fc-a0f8-476b-afea-2dfa433004c4

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_7e.hex_2d.Def_RNotes_P2M_PartII_entry_3_5_6_b_aux
import Definitions.hex_fe.hex_e5.Def_RNotes_PartII_Chapter03_Entry_3_5_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_6_b`

Title: Modulus-seven theta representation 6b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.6, p. 73, eq. (3.5.17).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_6.secondStatement_proof`. rnote proves thetaQuotient = productQuotient on norm q < 1, with product side (q^7;q^7) theta(-q,-q^6) / ((q^2;q^2) theta(q^3,q^4)).
Difference: Summability of the source terms is not exported.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) =
      (((qPochInf (q ^ (7)) (q ^ (7))) * (ramanujanTheta (-(q ^ (1))) (-(q ^ (6))))) / ((qPochInf (q ^ (2)) (q ^ (2))) * (ramanujanTheta (q ^ (3)) (q ^ (4))))) := by
  exact ⟨source_summable_356 q hq, by simpa using identity_356b q hq⟩
