-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:58:36.92348+00:00
-- url     : https://prove2.me/submissions/37eb2da0-0c7d-49f7-9271-c31e0fe821da

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_d3.hex_ab.Def_RNotes_PartI_Chapter09_Entry_9_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_3`

Title: Doubled triangular false theta transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.3, p. 229, eq. (9.3.6).
Follows from: `RNotes.PartI.Chapter09.Entry_9_3_3.identity` (hypothesis `‖q‖ < 1`), conclusion `RNotes.PartI.Chapter09.Entry_9_3_3.literalStatement q`.
Difference: none visible in the identity itself.
Difference: the stub adds Summable of both sides, which rnote does not export; they follow from `RNotes.PartII.Chapter01.RogersFine.leftTerm_summable` and `RNotes.PartII.Chapter01.RogersFine.rightTerm_summable` at `(q, -q ^ 3, q ^ 2, q)` through `RNotes.PartI.Chapter09.Entry_9_3_3.leftTerm_eq` (division by `1 + q`) and `rightTerm_eq` (factor `(1 - q) * (1 + q)`); the right side is also directly a geometric-type bound.
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ ((2 * n) * (n + 1))))) ∧
    (∑' n : ℕ, (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ ((2 * n) * (n + 1))))) := by
  have hp (a Q : ℂ) (n : ℕ) :
      qPoch a Q n = RNotes.Upstream.finiteQPoch a Q n := by
    induction n with
    | zero =>
        simp only [qPoch, Finset.range_zero, Finset.prod_empty,
          RNotes.Upstream.finiteQPoch_zero]
    | succ n ih =>
        rw [RNotes.Upstream.finiteQPoch_succ, ← ih]
        simp only [qPoch, Finset.prod_range_succ]
  have hQ : ‖q ^ 2‖ < 1 :=
    RNotes.PartI.Chapter09.Entry_9_3_3.norm_pow_lt_one q hq 2 (by norm_num)
  have hB : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg]
    exact RNotes.PartI.Chapter09.Entry_9_3_3.norm_pow_lt_one q hq 3 (by norm_num)
  have hdom : RNotes.PartII.Chapter01.RogersFine.sourceDomain (q ^ 2) q :=
    ⟨hQ, hq⟩
  have hden : RNotes.PartII.Chapter01.RogersFine.DenominatorAdmissible
      (-q ^ 3) (q ^ 2) :=
    fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hB hQ n
  have hm : (1 - q) ≠ 0 := by
    intro h
    have he : q = 1 := by linear_combination -h
    rw [he, norm_one] at hq
    exact lt_irrefl _ hq
  have hpq : (1 + q) ≠ 0 := by
    intro h
    have he : q = -1 := by linear_combination h
    rw [he, norm_neg, norm_one] at hq
    exact lt_irrefl _ hq
  have hc : (1 - q) * (1 + q) ≠ 0 := mul_ne_zero hm hpq
  have hL : Summable (RNotes.PartI.Chapter09.Entry_9_3_3.literalLeftTerm q) := by
    have hs := (RNotes.PartII.Chapter01.RogersFine.leftTerm_summable
      q (-q ^ 3) (q ^ 2) q hdom hden).div_const (1 + q)
    simpa only [← RNotes.PartI.Chapter09.Entry_9_3_3.leftTerm_eq q] using hs
  have hR : Summable (RNotes.PartI.Chapter09.Entry_9_3_3.literalRightTerm q) := by
    have hs := (RNotes.PartII.Chapter01.RogersFine.rightTerm_summable
      q (-q ^ 3) (q ^ 2) q hdom hden).mul_left (((1 - q) * (1 + q))⁻¹)
    simpa only [RNotes.PartI.Chapter09.Entry_9_3_3.rightTerm_eq q hq,
      inv_mul_cancel_left₀ hc] using hs
  simp only [hp]
  exact ⟨hL, hR, RNotes.PartI.Chapter09.Entry_9_3_3.identity q hq⟩
