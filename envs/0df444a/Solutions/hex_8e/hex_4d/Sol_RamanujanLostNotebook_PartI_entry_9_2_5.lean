-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:58:13.787285+00:00
-- url     : https://prove2.me/submissions/80b22b95-edb4-49d4-a20a-68a521c7a9b2

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_5`

Title: Base-four square-exponent transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.5, p. 226, eq. (9.2.7).
Follows from: `RNotes.PartI.Chapter09.Entry_9_2_5.identity` (hypotheses `‖q‖ < 1`, `‖a * q‖ < 1`), conclusion `RNotes.PartI.Chapter09.Entry_9_2_5.literalStatement a q`.
Difference: rnote's right exponent is `q ^ (2 * n ^ 2 + 2 * n)`; the stub writes `q ^ ((2 * n) * n + 2 * n)`.
Difference: the stub adds Summable of both sides, which rnote does not export; they follow from `RNotes.PartII.Chapter01.RogersFine.leftTerm_summable` and `RNotes.PartII.Chapter01.RogersFine.rightTerm_summable` at `(0, a * q ^ 3, q ^ 2, -(a * q))` through `RNotes.PartI.Chapter09.Entry_9_2_5.leftTerm_eq` and `rightTerm_eq` (the latter divides by `(1 - a * q) * (1 + a * q)`, nonzero since `‖a * q‖ < 1`).
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ n)) / (qPoch (a * q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (((2 * n) * n) + (2 * n)))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 4) (n + 1)))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ n)) / (qPoch (a * q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (((2 * n) * n) + (2 * n)))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 4) (n + 1)))) := by
  have hPoch (x r : ℂ) (n : ℕ) :
      qPoch x r n = RNotes.Upstream.finiteQPoch x r n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range x r n).symm
  have hexp (n : ℕ) : (2 * n) * n + 2 * n = 2 * n ^ 2 + 2 * n := by
    ring
  have h1 : (1 - a * q) ≠ 0 := by
    intro h
    have he : a * q = 1 := by linear_combination -h
    rw [he, norm_one] at haq
    exact lt_irrefl _ haq
  have h2 : (1 + a * q) ≠ 0 := by
    intro h
    have he : a * q = -1 := by linear_combination h
    rw [he, norm_neg, norm_one] at haq
    exact lt_irrefl _ haq
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haq3 : ‖a * q ^ 3‖ < 1 := by
    rw [show a * q ^ 3 = (a * q) * q ^ 2 by ring, norm_mul]
    calc
      ‖a * q‖ * ‖q ^ 2‖ ≤ ‖a * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hq2.le (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact haq
  have hsource :
      RNotes.PartII.Chapter01.RogersFine.sourceDomain (q ^ 2) (-(a * q)) :=
    ⟨hq2, by rw [norm_neg]; exact haq⟩
  have hb : RNotes.PartII.Chapter01.RogersFine.DenominatorAdmissible
      (a * q ^ 3) (q ^ 2) :=
    fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ haq3 hq2 n
  have hRFleft := RNotes.PartII.Chapter01.RogersFine.leftTerm_summable
    0 (a * q ^ 3) (q ^ 2) (-(a * q)) hsource hb
  have hRFright := RNotes.PartII.Chapter01.RogersFine.rightTerm_summable
    0 (a * q ^ 3) (q ^ 2) (-(a * q)) hsource hb
  have hleft : Summable (fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_2_5.literalLeftTerm a q n) := by
    refine (hRFleft.mul_right ((1 - a * q)⁻¹)).congr (fun n => ?_)
    rw [RNotes.PartI.Chapter09.Entry_9_2_5.leftTerm_eq a q n, div_eq_mul_inv]
  let c : ℂ := (1 - a * q) * (1 + a * q)
  have hc : c ≠ 0 := mul_ne_zero h1 h2
  have hright : Summable (fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm a q n) := by
    refine (hRFright.mul_left c⁻¹).congr (fun n => ?_)
    calc
      c⁻¹ * RNotes.PartII.Chapter01.RogersFine.rightTerm
          0 (a * q ^ 3) (q ^ 2) (-(a * q)) n =
          c⁻¹ * (c * RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm a q n) := by
        exact congrArg (fun z : ℂ => c⁻¹ * z)
          (RNotes.PartI.Chapter09.Entry_9_2_5.rightTerm_eq a q hq haq n)
      _ = RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm a q n := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simp only [hPoch, hexp]
  exact ⟨hleft, hright, RNotes.PartI.Chapter09.Entry_9_2_5.identity a q hq haq⟩
