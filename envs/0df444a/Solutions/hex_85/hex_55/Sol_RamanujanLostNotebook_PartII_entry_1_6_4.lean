-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:24.567643+00:00
-- url     : https://prove2.me/submissions/7c1ec6f4-c467-4715-84ed-037fe68445ce

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_4`

Title: Geometric and Gaussian series equality.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.4, p. 25, eq. (1.6.2).
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_4.identity`. `Entry_1_6_4.identity` under ‖q‖<1, ‖a*q‖<1 (the node's hypotheses) states the node's equality; summability `leftTerm_summable`, `rightTerm_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote writes -a*q for -(a*q): equal.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-(a * q)) q n) ∧
    (∑' n : ℕ, (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-(a * q)) q n) := by
  have htermL : (fun n : ℕ => (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_4.leftTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_4.leftTerm
    simp only [qPoch_eq_finiteQPoch]
    ring_nf
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (-(a * q)) q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_4.rightTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_4.rightTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
    ring_nf
  have hsumL : Summable (fun n : ℕ => (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_6_4.leftTerm_summable a q ⟨hq, ha⟩
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (-(a * q)) q n) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_6_4.rightTerm_summable a q ⟨hq, ha⟩
  have hval : (∑' n : ℕ, (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) /
        qPoch (-(a * q)) q n) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_6_4.leftSeries a q =
      RNotes.PartII.Chapter01.Entry_1_6_4.rightSeries a q
    rw [RNotes.PartII.Chapter01.Entry_1_6_4.identity a q ⟨hq, ha⟩]
  exact ⟨hsumL, hsumR, hval⟩
