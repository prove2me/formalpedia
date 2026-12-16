-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:13.824247+00:00
-- url     : https://prove2.me/submissions/21fab590-0718-45be-aefa-08dc96040cf4

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_c2.hex_7d.Def_RNotes_PartII_Chapter01_Entry_1_4_12
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_12`

Title: Gaussian transformation with an integer base change.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.12, p. 19, eq. (1.4.20).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_12.identity`. `Entry_1_4_12.identity` for positive integer h under ‖q‖<1, ‖a‖<1, ‖b‖<1 is exactly (-b*q^h;q^h)_infty * L = (-a*q;q)_infty * R; summability `leftSeries_summable`, `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node's variable n is rnote's h.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hn : 0 < n) :
    Summable (fun m : ℕ =>
      a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) ∧
    Summable (fun m : ℕ =>
      b ^ m * q ^ (n * (m * (m + 1) / 2)) / (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) ∧
    qPochInf (-b * q ^ n) (q ^ n) *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) =
      qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (n * (m * (m + 1) / 2)) /
          (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) := by
  have htermL : (fun m : ℕ => a ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m))
      = fun m : ℕ => RNotes.PartII.Chapter01.Entry_1_4_12.leftTerm a b q n m := by
    funext m
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_12.leftTerm
    rw [RNotesQseries.triangular]
  have htermR : (fun m : ℕ => b ^ m * q ^ (n * (m * (m + 1) / 2)) /
      (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m)))
      = fun m : ℕ => RNotes.PartII.Chapter01.Entry_1_4_12.rightTerm a b q n m := by
    funext m
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_12.rightTerm
    rw [RNotesQseries.triangular, pow_mul]
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_12.sourceDomain a b q := ⟨hq, ha, hb⟩
  have hsumL : Summable (fun m : ℕ => a ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_12.leftSeries_summable a b q n hsource hn
  have hsumR : Summable (fun m : ℕ => b ^ m * q ^ (n * (m * (m + 1) / 2)) /
      (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_12.rightSeries_summable a b q n hsource hn
  have hval : qPochInf (-b * q ^ n) (q ^ n) *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) /
          (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) =
      qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (n * (m * (m + 1) / 2)) /
          (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_4_12.statement a b q n
    exact RNotes.PartII.Chapter01.Entry_1_4_12.identity a b q n hsource hn
  exact ⟨hsumL, hsumR, hval⟩
