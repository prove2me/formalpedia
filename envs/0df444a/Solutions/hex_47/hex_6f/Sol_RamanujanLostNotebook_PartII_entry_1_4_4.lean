-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:25.216024+00:00
-- url     : https://prove2.me/submissions/b3384837-e18e-433b-908f-309276dc48b4

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_e1.hex_67.Def_RNotes_PartII_Chapter01_Entry_1_4_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_4`

Title: Even-index series transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.4, p. 14, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_4.regularLocus`. `Entry_1_4_4.regularLocus` under ‖q‖<1, ‖a‖<1, ‖b‖<1 gives left = right/((a*q^2;q^2)_infty (b*q;q)_infty), the node's identity; summability `leftSeries_summable`, `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote's left summand is (a*q^2)^n/(...), node's a^n*q^(2n)/(...): equal.
Difference: Exponent q^(n(n+1)/2) is triangular n.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
        q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
      (∑' n : ℕ, a ^ n * q ^ (2 * n) / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) =
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
            q ^ (n * (n + 1) / 2) / qPoch q q n) := by
  have htermL : (fun n : ℕ => a ^ n * q ^ (2 * n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n)))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_4.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_4.leftTerm
    rw [mul_pow, pow_mul]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
        q ^ (n * (n + 1) / 2) / qPoch q q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_4.rightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_4.rightTerm
    rw [RNotesQseries.triangular]
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_4.sourceDomain a b q :=
    ⟨hq, ha, hb⟩
  have hsumL : Summable (fun n : ℕ => a ^ n * q ^ (2 * n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_4.leftSeries_summable a b q hsource
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
        q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_4.rightSeries_summable a b q hsource
  have hval : (∑' n : ℕ, a ^ n * q ^ (2 * n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q (2 * n))) =
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q ^ 2) (q ^ 2) n * b ^ n *
            q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_4_4.leftSeries a b q =
      1 / (RNotes.qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        RNotes.qPochhammerInfinity (b * q) q) *
          RNotes.PartII.Chapter01.Entry_1_4_4.rightSeries a b q
    rw [RNotes.PartII.Chapter01.Entry_1_4_4.regularLocus a b q hsource]
    rw [div_eq_mul_inv]
    ring
  exact ⟨hsumL, hsumR, hval⟩
