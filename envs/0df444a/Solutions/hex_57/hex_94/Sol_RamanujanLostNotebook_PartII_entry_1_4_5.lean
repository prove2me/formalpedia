-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:33.002992+00:00
-- url     : https://prove2.me/submissions/e1ffc74d-0d8c-4429-bf35-e7e6cb6da052

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_9b.hex_f2.Def_RNotes_PartII_Chapter01_Entry_1_4_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_5`

Title: Corrected product-pair summation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.5, p. 15, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_5.identity`. `Entry_1_4_5.identity` : left = (-q;q)_infty (-a*q;q)_infty * right under ‖q‖<1 and (-a*q;q)_n ≠ 0 for all n (the node's ha); summability `leftSeries_summable` (chapter domain only) and `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) ∧
      Summable (fun n : ℕ => qPoch q (q ^ 2) n * q ^ (2 * n) / qPoch (-(a * q)) q (2 * n + 1)) ∧
      (∑' n : ℕ, qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) =
        qPochInf (-q) q * qPochInf (-(a * q)) q *
          (∑' n : ℕ, qPoch q (q ^ 2) n * q ^ (2 * n) / qPoch (-(a * q)) q (2 * n + 1)) := by
  have harg : (-(a * q) : ℂ) = -a * q := by ring
  have htermL : (fun n : ℕ => qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_5.leftTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_5.leftTerm
    simp only [qPoch_eq_finiteQPoch]
    rw [harg]
  have htermR : (fun n : ℕ => qPoch q (q ^ 2) n * q ^ (2 * n) /
      qPoch (-(a * q)) q (2 * n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_5.rightTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_5.rightTerm
    simp only [qPoch_eq_finiteQPoch]
    rw [harg]
  have hden : RNotes.PartII.Chapter01.Entry_1_4_5.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (k + 1) = -1 := by
      have hmul : a * q ^ (k + 1) = -((-a * q) * q ^ k) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact ha k h'
  have hsumL : Summable (fun n : ℕ => qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_5.leftSeries_summable a q hq
  have hsumR : Summable (fun n : ℕ => qPoch q (q ^ 2) n * q ^ (2 * n) /
      qPoch (-(a * q)) q (2 * n + 1)) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_5.rightSeries_summable a q hq hden
  have hval : (∑' n : ℕ, qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) =
      qPochInf (-q) q * qPochInf (-(a * q)) q *
        (∑' n : ℕ, qPoch q (q ^ 2) n * q ^ (2 * n) / qPoch (-(a * q)) q (2 * n + 1)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_4_5.leftSeries a q =
      qPochInf (-q) q * qPochInf (-(a * q)) q *
        RNotes.PartII.Chapter01.Entry_1_4_5.rightSeries a q
    have hinf1 : qPochInf (-q) q = RNotes.qPochhammerInfinity (-q) q := rfl
    have hinf2 : qPochInf (-(a * q)) q = RNotes.qPochhammerInfinity (-(a * q)) q := rfl
    rw [hinf1, hinf2, harg]
    rw [RNotes.PartII.Chapter01.Entry_1_4_5.identity a q hq hden]
  exact ⟨hsumL, hsumR, hval⟩
