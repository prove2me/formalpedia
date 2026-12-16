-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:57:00.811361+00:00
-- url     : https://prove2.me/submissions/5c4ae4e9-0749-4bea-a01b-4c757452e80e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_1c.hex_6b.Def_RNotes_P2M_PartII_entry_3_4_8_aux
import Definitions.hex_66.hex_9d.Def_RNotes_PartII_Chapter03_Entry_3_4_8
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_8`

Title: One-parameter bilateral Appell identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.8, p. 68.
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_8.regularLocusIdentity`. rnote proves the identity under printedDomain a q and DenominatorAdmissible a q; it is the b = 1 specialization of Entry 3.4.7 through the bridge lemmas *_eq_entry347_*.
Difference: Summability is not exported in this module; transport from Entry 3.4.7 using firstTerm_eq_entry347_secondTerm and secondTerm_eq_entry347_firstTerm.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (has : 1 + a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-q / a) q n ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0) :
    Summable (fun n : ℕ => (((qPoch (-1 : ℂ) q (n+1)) * (qPoch ((-a) * q) q (n))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (n^2)) / (((a ^ (n)) * (qPoch (-q) q (n))) * (qPoch ((-q) / a) q (n))))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / ((1 : ℂ) + (a * (q ^ (n)))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)*(n+2)/2)) / ((1 : ℂ) + ((q ^ (n+1)) / a)))) ∧
    ((∑' n : ℕ, (((qPoch (-1 : ℂ) q (n+1)) * (qPoch ((-a) * q) q (n))) * (q ^ (n+1)))) + (((1 : ℂ) / ((1 : ℂ) + a)) * (∑' n : ℕ, ((q ^ (n^2)) / (((a ^ (n)) * (qPoch (-q) q (n))) * (qPoch ((-q) / a) q (n))))))) =
      (((qPochInf ((-a) * q) q) / (qPochInf (q ^ (2)) (q ^ (2)))) * ((∑' n : ℕ, ((q ^ (n*(n+1)/2)) / ((1 : ℂ) + (a * (q ^ (n)))))) + (((1 : ℂ) / a) * (∑' n : ℕ, ((q ^ ((n+1)*(n+2)/2)) / ((1 : ℂ) + ((q ^ (n+1)) / a))))))) := by
  exact ⟨first_summable_348 a q hq ha,
    second_summable_348 a q hq ha has hfin hlin,
    firstLambert_summable_348 a q hq ha,
    secondLambert_summable_348 a q hq ha,
    identity_348 a q hq ha has hfin hlin⟩
