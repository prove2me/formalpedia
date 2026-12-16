-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:53.694659+00:00
-- url     : https://prove2.me/submissions/028145a9-92b7-42b1-9de2-07719074cd64

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_8f.hex_a0.Def_RNotes_P2M_PartII_entry_3_4_7_aux
import Definitions.hex_c4.hex_00.Def_RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_7`

Title: Two-parameter bilateral Appell identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.7, p. 67, eq. (3.4.11).
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_7.regularLocusIdentity`. rnote proves the identity under printedDomain a b q and DenominatorAdmissible a b q, matching the node's hypotheses; q = 0 is handled by statement_zero.
Difference: The node's fourth series has the factor 1/a outside the sum, rnote's secondLambertTerm has the inverse of a inside; equal after pulling a constant out of a tsum.
Difference: Summability is exported: firstTerm_summable, secondTerm_summable, firstLambertTerm_summable, secondLambertTerm_summable.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a b : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-1 / a) q (n + 1) ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0)
    (hb : b ≠ 0) (hbfin : ∀ n : ℕ, qPoch (-q / b) q n ≠ 0)
    (hbinf : qPochInf (-q / b) q ≠ 0) :
    Summable (fun n : ℕ => ((q ^ (n^2)) / ((((a ^ (n+1)) * (b ^ (n))) * (qPoch ((-1 : ℂ) / a) q (n+1))) * (qPoch ((-q) / b) q (n))))) ∧
    Summable (fun n : ℕ => (((qPoch ((-a) * q) q (n)) * (qPoch (-b) q (n+1))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => (((b ^ (n)) * (q ^ (n*(n+1)/2))) / ((1 : ℂ) + (a * (q ^ (n)))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)*(n+2)/2)) / ((b ^ (n+1)) * ((1 : ℂ) + ((q ^ (n+1)) / a))))) ∧
    ((∑' n : ℕ, ((q ^ (n^2)) / ((((a ^ (n+1)) * (b ^ (n))) * (qPoch ((-1 : ℂ) / a) q (n+1))) * (qPoch ((-q) / b) q (n))))) + (∑' n : ℕ, (((qPoch ((-a) * q) q (n)) * (qPoch (-b) q (n+1))) * (q ^ (n+1))))) =
      (((qPochInf ((-a) * q) q) / ((qPochInf q q) * (qPochInf ((-q) / b) q))) * ((∑' n : ℕ, (((b ^ (n)) * (q ^ (n*(n+1)/2))) / ((1 : ℂ) + (a * (q ^ (n)))))) + (((1 : ℂ) / a) * (∑' n : ℕ, ((q ^ ((n+1)*(n+2)/2)) / ((b ^ (n+1)) * ((1 : ℂ) + ((q ^ (n+1)) / a)))))))) := by
  exact ⟨first_summable_347 q a b hq ha hfin hlin hb hbfin hbinf,
    second_summable_347 q a b hq ha hb,
    firstLambert_summable_347 q a b hq ha hb,
    secondLambert_summable_347 q a b hq ha hb,
    identity_347 q a b hq ha hfin hlin hb hbfin hbinf⟩
