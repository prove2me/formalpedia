-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_16
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:18.878565+00:00
-- url     : https://prove2.me/submissions/f4ca30b8-31cd-4511-9638-50787b5581ae

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_f0.hex_6e.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Continuity
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_16`

Title: Bilinear Watson transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.16, p. 89.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_16_Continuity.identity`. rnote proves, for ‖q‖<1 and (-aq;q)_n, (-bq;q)_n nonzero for all n (this is `correctedDomain a b q`, exactly the node's hq and hregular), the corrected Watson-limit identity (abq;q)_inf * sum a^n b^n q^(n^2)/((-aq;q)_n(-bq;q)_n) = correctedRightSeries, where the zeroth right term is 1 (very-well-poised polynomial continuation `vwpContinuation`). Summability of the left series is
`Entry_4_2_16.leftTerm_summable`. The node's HasSum over n+1 follows by splitting off the n=0 term (equal to 1); the (n+1) term of correctedRightTerm matches the node's summand, with vwpContinuation (ab) q (n+1) = (1 - ab q^(2(n+1))) (abq;q)_n and exponent n(3n+1)/2 = sourceExponent n.
Difference: node states the tail from index n+1 and moves the constant 1 to the right side; rnote states the full series with zeroth term 1 (one-term split needed).
Difference: node states HasSum for the tail; rnote states tsum equality, with right-series summability given separately by `Entry_4_2_16.correctedRightTerm_summable` (and left-series summability by `Entry_4_2_16.leftTerm_summable`).
Difference: node's hregular is `1 + a q^(k+1) <> 0` for all k, rnote's is finiteQPoch (-a q) q n <> 0 for all n (equivalent).
Difference: rnote's extra `literalIdentity` (printed denominators, negative-index convention) is not needed.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : (∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0)) :
    Summable (fun n : ℕ =>
      a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch (-a * q) q n * qPoch (-b * q) q n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * b * q) q ((n + 1) - 1) * (1 - a * b * q ^ (2 * (n + 1))) * qPoch (-a) q (n + 1) * qPoch (-b) q (n + 1) * a ^ (n + 1) * b ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) / (qPoch q q (n + 1) * qPoch (-a * q) q (n + 1) * qPoch (-b * q) q (n + 1)))
      ((qPochInf (a * b * q) q) * (∑' n : ℕ,
        a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch (-a * q) q n * qPoch (-b * q) q n)) + (-1)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ),
      qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
    intro x y m
    change qPoch x y m = RNotesQseries.qPoch x y m
    rw [hqPoch_prod]
    rfl
  have hdom : RNotes.PartII.Chapter04.Entry_4_2_16.correctedDomain a b q := by
    refine ⟨hq, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [RNotes.Upstream.finiteQPoch_succ]
          apply mul_ne_zero ih
          have hfac : (-a * q) * q ^ n = -(a * q ^ (n + 1)) := by ring
          rw [hfac]
          have hfac2 : 1 - (-(a * q ^ (n + 1))) = 1 + a * q ^ (n + 1) := by ring
          rw [hfac2]
          exact hregular.1 n
    · intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [RNotes.Upstream.finiteQPoch_succ]
          apply mul_ne_zero ih
          have hfac : (-b * q) * q ^ n = -(b * q ^ (n + 1)) := by ring
          rw [hfac]
          have hfac2 : 1 - (-(b * q ^ (n + 1))) = 1 + b * q ^ (n + 1) := by ring
          rw [hfac2]
          exact hregular.2 n
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_16.leftTerm a b q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_16.leftTerm_summable a b q hdom
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm a b q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm_summable a b q hdom
  have hid := RNotes.PartII.Chapter04.Entry_4_2_16.identity a b q hdom
  simp only [RNotes.PartII.Chapter04.Entry_4_2_16.correctedStatement] at hid
  have hrightTail : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm a b q (n + 1)) :=
    (summable_nat_add_iff 1).2 hright
  have htail : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm a b q (n + 1))
      (RNotes.qPochhammerInfinity (a * b * q) q *
        RNotes.PartII.Chapter04.Entry_4_2_16.leftSeries a b q - 1) := by
    have hsplit := RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightSeries_eq_one_add_tail a b q hdom
    have htail_eq : (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm a b q (n + 1)) =
        RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightSeries a b q - 1 := by
      rw [hsplit]
      ring
    convert hrightTail.hasSum using 1
    rw [htail_eq, ← hid]
  refine ⟨?_, ?_⟩
  · convert hleft using 1
    funext n
    simp only [hqPoch_eq]
    simp only [RNotes.PartII.Chapter04.Entry_4_2_16.leftTerm]
  · convert htail using 1
    · funext n
      rw [show (n + 1) - 1 = n by omega]
      simp only [hqPoch_eq]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_16.correctedRightTerm,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
      have hexp : (n + 1) * (3 * (n + 1) + 1) / 2 =
          RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent (n + 1) :=
        (RNotes.PartII.Chapter04.Entry_4_2_16.sourceExponent_eq_printed (n + 1)).symm
      rw [hexp]
      ring_nf
    · simp only [hqPoch_eq]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_16.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_2_16.leftTerm,
        qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
      ring
