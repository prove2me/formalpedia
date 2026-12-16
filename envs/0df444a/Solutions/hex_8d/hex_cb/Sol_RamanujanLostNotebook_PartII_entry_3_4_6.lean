-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:42.820016+00:00
-- url     : https://prove2.me/submissions/b1fe69e6-61e9-4523-a717-152f5270d25e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_e3.hex_e7.Def_RNotes_P2M_PartII_entry_3_4_6_aux
import Definitions.hex_5a.hex_0f.Def_RNotes_PartII_Chapter03_Entry_3_4_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_6`

Title: Bilateral Gaussian series with positive Pochhammer factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.6, p. 66, eq. (3.4.10).
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_6.statement_of_chapterDomain`. rnote proves the identity on norm q < 1.
Difference: The summability conjuncts are not exported here. The third is available as Chapter01.Entry_1_4_9.leftSeries_summable (same term q^triangular n over the square of the finite product); the first two need routine bounds.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (2*n^2+3*n+1)) / (qPoch q (q ^ (2)) (n+1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2+n)))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / ((qPoch q q (n)) ^ (2)))) ∧
    ((∑' n : ℕ, ((q ^ (2*n^2+3*n+1)) / (qPoch q (q ^ (2)) (n+1)))) + (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2+n))))) =
      (((qPochInf (q ^ (2)) (q ^ (2))) ^ (2)) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / ((qPoch q q (n)) ^ (2))))) := by
  exact ⟨first_summable_346 q hq, second_summable_346 q hq,
    third_summable_346 q hq, identity_346 q hq⟩
