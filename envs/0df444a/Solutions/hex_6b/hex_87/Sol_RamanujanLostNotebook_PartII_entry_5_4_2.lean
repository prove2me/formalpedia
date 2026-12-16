-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:31:28.630292+00:00
-- url     : https://prove2.me/submissions/949accf4-2aac-4db9-b8fc-1265b73251b5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_3d.hex_91.Def_RNotes_PartII_Chapter05_Entry_5_4_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_4_2`

Title: False theta correction of the cubic residue identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.2, p. 109.
Follows from: `RNotes.PartII.Chapter05.Entry_5_4_2.correctedIdentity`. rnote's `Entry_5_4_2.correctedIdentity` (hypothesis norm q < 1) states sourceSeries q = positiveSeries q - negativeSeries q, with sourceTerm = (-1)^n (q^3;q^3)_n q^(n(n+1)/2)/(q;q)_(2n+1), positiveTerm m = q^(9m^2+3m), negativeTerm m = q^(9m^2+15m+6): the node's statement. Summability: `sourceTerm_summable`, `positiveTerm_summable`, `negativeTerm_summable`, all on norm q < 1, so the node's three
conjuncts follow. rnote also proves that the printed form (right side ramanujanTheta(q^12,q^6), i.e. a sum rather than a difference) is false (`printedStatement_oneHalf_false`), which is why the node is the corrected version.
Difference: rnote states a tsum equality (sourceSeries = positiveSeries - negativeSeries) with separate summability lemmas; the node packages them as HasSum plus two Summable conjuncts.
Difference: Node and rnote agree on the corrected right side (difference of the two tails).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (q ^ 3) (q ^ 3) n /
        qPoch q q (2 * n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, q ^ (9 * n ^ 2 + 3 * n)) -
        (∑' n : ℕ, q ^ (9 * n ^ 2 + 15 * n + 6))) ∧
    Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 3 * n)) ∧
    Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 15 * n + 6)) := by
  have htermS : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (q ^ 3) (q ^ 3) n /
      qPoch q q (2 * n + 1) * q ^ (n * (n + 1) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_2.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_4_2.sourceTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
    ring
  have hsumP : Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 3 * n)) :=
    RNotes.PartII.Chapter05.Entry_5_4_2.positiveTerm_summable q hq
  have hsumN : Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 15 * n + 6)) :=
    RNotes.PartII.Chapter05.Entry_5_4_2.negativeTerm_summable q hq
  have hval : HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (q ^ 3) (q ^ 3) n /
      qPoch q q (2 * n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, q ^ (9 * n ^ 2 + 3 * n)) -
        (∑' n : ℕ, q ^ (9 * n ^ 2 + 15 * n + 6))) := by
    rw [htermS]
    change HasSum (fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_2.sourceTerm q n)
      (RNotes.PartII.Chapter05.Entry_5_4_2.positiveSeries q -
        RNotes.PartII.Chapter05.Entry_5_4_2.negativeSeries q)
    change HasSum (fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_2.sourceTerm q n)
      (RNotes.PartII.Chapter05.Entry_5_4_2.falseThetaDifference q)
    rw [← RNotes.PartII.Chapter05.Entry_5_4_2.correctedIdentity q hq]
    exact (RNotes.PartII.Chapter05.Entry_5_4_2.sourceTerm_summable q hq).hasSum
  exact ⟨hval, hsumP, hsumN⟩
