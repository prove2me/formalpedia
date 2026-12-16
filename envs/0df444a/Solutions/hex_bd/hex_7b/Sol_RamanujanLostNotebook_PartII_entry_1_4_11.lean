-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:07.353645+00:00
-- url     : https://prove2.me/submissions/7be4e582-e48e-47c3-bc3e-b4540ef75915

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_f2.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_4_11
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_11`

Title: Doubled partial-theta correction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.11, p. 19, eq. (1.4.19).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_11.identity`. `Entry_1_4_11.identity`: leftSeries q = (1 + 2*sum_(n) (-1)^(n+1) q^(triangular(n+1)))/(q;q)_infty^2 on ‖q‖<1; summability `leftSeries_summable` and `falseThetaSeries_summable` (shifted tail summable by dropping the n=0 term).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node's tail sum is sum_n (-1)^(n+1) q^((n+1)(n+2)/2); rnote's `falseThetaTail` is the same sum (falseThetaTerm (n+1)).
Difference: Node writes 1/(q)_infty^2 * (...), rnote (...)/(q)_infty^2.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (2 * n) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2)) ∧
    (∑' n : ℕ, q ^ (2 * n) / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 *
        (1 + 2 * (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2))) := by
  have htermL : (fun n : ℕ => q ^ (2 * n) / qPoch q q n ^ 2)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_11.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_11.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have htermTail : (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_11.falseThetaTerm q (n + 1) := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_11.falseThetaTerm
    simp only [RNotesQseries.triangular]
  have hsumL : Summable (fun n : ℕ => q ^ (2 * n) / qPoch q q n ^ 2) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_11.leftSeries_summable q hq
  have hsumTail : Summable (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2)) := by
    rw [htermTail]
    simpa using (summable_nat_add_iff 1).2
      (RNotes.PartII.Chapter01.Entry_1_4_11.falseThetaSeries_summable q hq)
  have hval : (∑' n : ℕ, q ^ (2 * n) / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 *
        (1 + 2 * (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2))) := by
    rw [htermL, htermTail]
    change RNotes.PartII.Chapter01.Entry_1_4_11.leftSeries q =
      1 / qPochInf q q ^ 2 *
        (1 + 2 * RNotes.PartII.Chapter01.Entry_1_4_11.falseThetaTail q)
    have hinf : qPochInf q q = RNotes.qPochhammerInfinity q q := rfl
    rw [hinf]
    rw [RNotes.PartII.Chapter01.Entry_1_4_11.identity q hq]
    simp only [RNotes.PartII.Chapter01.Entry_1_4_11.rightNumerator]
    ring
  exact ⟨hsumL, hsumTail, hval⟩
