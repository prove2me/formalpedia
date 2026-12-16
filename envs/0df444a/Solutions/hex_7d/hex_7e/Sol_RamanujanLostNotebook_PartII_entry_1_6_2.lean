-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:09.449268+00:00
-- url     : https://prove2.me/submissions/490a4559-5f2e-41ed-96ff-431356bbfbb5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_13.hex_dc.Def_RNotes_PartII_Chapter01_Entry_1_6_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_2`

Title: Partial-theta series with an even-base denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.2, p. 25, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_2.regularLocusIdentity`. `Entry_1_6_2.regularLocusIdentity` under ‖q‖<1 and (-a*q^2;q^2)_n ≠ 0 for all n (the node's ha) states sum a^n q^(n^2) = sum over ℕ of a piecewise term (1 at index 0, then the node's summand with index n+1).
Difference: rnote's right series is a single tsum over ℕ of a piecewise function (value 1 at 0, the n+1-th printed term after); the node writes 1 + sum_n f(n+1). Translation needs `Summable.tsum_eq_zero_add` and summability of the tail (`continuedTerm_summable` and related lemmas are present).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2)) ∧
    Summable (fun n : ℕ => qPoch (-q) q n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) ∧
    (∑' n : ℕ, a ^ n * q ^ (n ^ 2)) =
      1 + (∑' n : ℕ, qPoch (-q) q n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) := by
  have htermSq : (fun n : ℕ => a ^ n * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm
    rfl
  have htermTail : (fun n : ℕ => qPoch (-q) q n * a ^ (n + 1) *
      q ^ ((n + 1) * (n + 2) / 2) / qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm a q (n + 1) := by
    funext n
    have htri : RNotesQseries.triangular (n + 1) = (n + 1) * (n + 2) / 2 := by
      unfold RNotesQseries.triangular
      rw [show (n + 1) * ((n + 1) + 1) = (n + 1) * (n + 2) by ring]
    conv_rhs => rw [show n + 1 = Nat.succ n by rfl]
    simp only [RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm]
    rw [htri]
    simp only [qPoch_eq_finiteQPoch]
    rw [show (-(a * q ^ 2) : ℂ) = -a * q ^ 2 by ring]
  have hden : RNotes.PartII.Chapter01.Entry_1_6_2.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (2 * k + 2) = -1 := by
      have hmul : a * q ^ (2 * k + 2) = -((-a * q ^ 2) * (q ^ 2) ^ k) := by
        rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [pow_mul]]
        rw [pow_add]
        ring
      rw [hmul, h]
    exact ha k h'
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hP : RNotes.qPochhammerInfinity (-a * q ^ 2) (q ^ 2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q ^ 2) (q ^ 2) hq2 hden
  have hcont := RNotes.PartII.Chapter01.Entry_1_6_2.continuedTerm_summable a q hq
  have hpt (n : ℕ) :
      RNotes.qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm a q n =
        RNotes.PartII.Chapter01.Entry_1_6_2.continuedTerm a q n := by
    cases n with
    | zero => simp [RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm,
          RNotes.PartII.Chapter01.Entry_1_6_2.continuedTerm]
    | succ n =>
        have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift
          (-a * q ^ 2) (q ^ 2) hq2 (n + 1)
        have hdenn : RNotes.Upstream.finiteQPoch
            (-(a * q ^ 2)) (q ^ 2) (n + 1) ≠ 0 := by
          simpa only [neg_mul] using hden (n + 1)
        rw [hsplit]
        unfold RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm
          RNotes.PartII.Chapter01.Entry_1_6_2.continuedTerm
        field_simp [hdenn]
  have hlit : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm a q n) := by
    have hg : Summable (fun n : ℕ =>
        RNotes.qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm a q n) :=
      hcont.congr fun n => (hpt n).symm
    exact (summable_mul_left_iff hP).mp hg
  have hsumSq : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2)) := by
    rw [htermSq]
    exact RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm_summable a q hq
  have hsumTail : Summable (fun n : ℕ => qPoch (-q) q n * a ^ (n + 1) *
      q ^ ((n + 1) * (n + 2) / 2) / qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) := by
    rw [htermTail]
    simpa using (summable_nat_add_iff 1).2 hlit
  have hval : (∑' n : ℕ, a ^ n * q ^ (n ^ 2)) =
      1 + (∑' n : ℕ, qPoch (-q) q n * a ^ (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) / qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) := by
    rw [htermSq, htermTail]
    change RNotes.PartII.Chapter01.Entry_1_6_2.squareSeries a q =
      1 + ∑' n : ℕ, RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm a q (n + 1)
    rw [RNotes.PartII.Chapter01.Entry_1_6_2.regularLocusIdentity a q hq hden]
    rw [RNotes.PartII.Chapter01.Entry_1_6_2.literalRightSeries]
    rw [hlit.tsum_eq_zero_add]
    simp [RNotes.PartII.Chapter01.Entry_1_6_2.literalRightTerm]
  exact ⟨hsumSq, hsumTail, hval⟩
