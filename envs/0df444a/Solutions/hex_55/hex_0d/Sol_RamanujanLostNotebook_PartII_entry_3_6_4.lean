-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:00.063619+00:00
-- url     : https://prove2.me/submissions/0a2f506d-ec8a-46c5-998d-e8becb3bca7d

import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_66.hex_6b.Def_RNotes_P2M_PartII_entry_3_6_4_aux
import Definitions.hex_56.hex_d9.Def_RNotes_PartII_Chapter03_Entry_3_6_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_4`

Title: Cubic theta identity with bilateral Lambert weight.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.4, p. 77, eq. (3.6.4).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_4.literalIdentity`. rnote proves the printed identity with the bilateral Lambert-type sum on the punctured disk (0 < norm q < 1), which is exactly the node's domain.
Difference: The node writes thetaPhi q * 2 * S; rnote writes phi q * (2 * S); equal by commutativity.
Difference: phi and psi are ramanujanTheta q q and Chapter01.Entry_1_6_6.psi, the same series as thetaPhi and thetaPsi.
Difference: Summability is exported: literalFirstTerm_summable (needs q != 0) and secondTerm_summable.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    Summable (fun z : ℤ => ((q ^ (z^2+z)) / ((1 : ℂ) + (q ^ (2*z))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)^2)) / ((1 : ℂ) + (q ^ (2*n+1))))) ∧
    ((((thetaPhi q) * (2 : ℂ)) * (∑' z : ℤ, ((q ^ (z^2+z)) / ((1 : ℂ) + (q ^ (2*z)))))) - (((8 : ℂ) * (thetaPsi (q ^ (2)))) * (∑' n : ℕ, ((q ^ ((n+1)^2)) / ((1 : ℂ) + (q ^ (2*n+1))))))) =
      ((thetaPhi (-q)) ^ (3)) := by
  exact ⟨first_summable_364 q hq hq0, second_summable_364 q hq, identity_364 q hq hq0⟩
