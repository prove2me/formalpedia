-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:55:55.82069+00:00
-- url     : https://prove2.me/submissions/7c4c034a-9d3b-4596-b368-2fda95c47ab7

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6b.hex_9e.Def_RNotes_P2M_PartII_entry_3_3_1_aux
import Definitions.hex_32.hex_60.Def_RNotes_PartII_Chapter03_Entry_3_3_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_3_1`

Title: Split unilateral form of the bilateral summation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.1, p. 56, eq. (3.3.1).
Follows from: `RNotes.PartII.Chapter03.Entry_3_3_1.entry_3_3_1`. rnote proves the Ramanujan 1psi1-type identity under sourceDomain and DenominatorAdmissible.
Difference: The node's extra infinite-nonvanishing hypothesis is harmless; q != 0 follows from the node's annulus hypotheses.
Difference: Summability of the two series is not exported by this module; use positiveTerm_summable and negativeTerm_summable in the 1psi1 file together with the specialization lemmas.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧ qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0)
    (hinf : qPochInf (a * q / c) (q ^ 2) * qPochInf (b * q / c) (q ^ 2) * qPochInf (a * q) (q ^ 2) * qPochInf (b * q) (q ^ 2) ≠ 0) :
    Summable (fun n : ℕ => ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) ∧
    Summable (fun n : ℕ => (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1)))) ∧
    ((∑' n : ℕ, ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) - (∑' n : ℕ, (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1))))) =
      (((((((1 : ℂ) - ((1 : ℂ) / c)) * (qPochInf ((q ^ (2)) / c) (q ^ (2)))) * (qPochInf (((a * b) * (q ^ (2))) / c) (q ^ (2)))) * (qPochInf (q ^ (2)) (q ^ (2)))) * (qPochInf (c * (q ^ (2))) (q ^ (2)))) / ((((qPochInf ((a * q) / c) (q ^ (2))) * (qPochInf ((b * q) / c) (q ^ (2)))) * (qPochInf (a * q) (q ^ (2)))) * (qPochInf (b * q) (q ^ (2))))) := by
  exact ⟨first_summable_331 q a b c hq ha hb hc hann hbq hfin,
    second_summable_331 q a b c hq ha hb hc hann hbq hfin,
    identity_331 q a b c hq ha hb hc hann hbq hfin⟩
