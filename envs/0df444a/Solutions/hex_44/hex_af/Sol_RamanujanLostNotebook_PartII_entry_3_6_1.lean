-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:58:44.987678+00:00
-- url     : https://prove2.me/submissions/9b912c94-f123-47be-970b-4b6e8073a45b

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_27.hex_91.Def_RNotes_P2M_PartII_entry_3_6_1_aux
import Definitions.hex_08.hex_a9.Def_RNotes_PartII_Chapter03_Entry_3_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_1`

Title: Parity decomposition with negative even factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.1, p. 74, eq. (3.6.1).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_1.statement_proof`. rnote proves (-q;-q)_infinity times the triangular series equals the sum of the two right series on norm q < 1, and exports all three summability lemmas (leftTerm_summable, firstRightTerm_summable, secondRightTerm_summable).
Difference: The exponent n*(n+1)/2 is rnote's triangular function; the second right sum is shifted by one in both statements.
Difference: Node assembles the three summability facts and the equality into one conjunction; rnote states them as separate theorems.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((q ^ (2*n^2+n)) / (qPoch (-(q ^ (2))) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((qPoch (-1 : ℂ) (q ^ (2)) (n+1)) * (q ^ ((n+1)^2)))) ∧
    ((qPochInf (-q) (-q)) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n))))) =
      ((∑' n : ℕ, ((q ^ (2*n^2+n)) / (qPoch (-(q ^ (2))) (q ^ (2)) (n)))) + (∑' n : ℕ, ((qPoch (-1 : ℂ) (q ^ (2)) (n+1)) * (q ^ ((n+1)^2))))) := by
  exact ⟨left_summable_361 q hq, first_right_summable_361 q hq,
    second_right_summable_361 q hq, identity_361 q hq⟩
