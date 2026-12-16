-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_3_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:57:12.124399+00:00
-- url     : https://prove2.me/submissions/dfd51027-e71c-4f4b-8d2c-4e55227f428c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_15.hex_31.Def_RNotes_P2M_PartII_entry_3_5_3_a_aux
import Definitions.hex_e9.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_5_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_3_a`

Title: Paired unilateral quintuple identity a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.3, p. 69, eq. (3.5.5).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_3.statement_of_chapterDomain`. rnote's statement is a conjunction of equation355 (secondSourceSeries = commonHalf - thetaCorrection) and equation356 (firstSourceSeries = commonHalf + thetaCorrection); this node is the first conjunct, equation355.
Difference: The theorem proves both equations together; the node uses only one conjunct.
Difference: Summability of the source terms is not exported; the module exports firstBalancedTerm_summable, secondBalancedTerm_summable, firstTransformedTerm_summable, secondTransformedTerm_summable and quadraticWeighted_summable.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ ((5*n^2+7*n+2)/2))) / (qPoch (-(q ^ (3))) (q ^ (5)) (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(15*n+7)/2)) * ((1 : ℂ) - (q ^ (8*n+4))))) ∧
    Summable (fun n : ℕ => ((q ^ ((15*n^2+13*n+2)/2)) * ((1 : ℂ) - (q ^ (2*n+1))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ ((5*n^2+7*n+2)/2))) / (qPoch (-(q ^ (3))) (q ^ (5)) (n+1)))) =
      ((((∑' n : ℕ, ((q ^ (n*(15*n+7)/2)) * ((1 : ℂ) - (q ^ (8*n+4))))) / (2 : ℂ)) + ((∑' n : ℕ, ((q ^ ((15*n^2+13*n+2)/2)) * ((1 : ℂ) - (q ^ (2*n+1))))) / (2 : ℂ))) + ((-1 : ℂ) * ((ramanujanTheta (-(q ^ (2))) (-(q ^ (8)))) / ((2 : ℂ) * (qPochInf (-q) q))))) := by
  exact ⟨second_source_summable_353 q hq, first_balanced_summable_353 q hq,
    second_balanced_summable_353 q hq, identity_353a q hq⟩
