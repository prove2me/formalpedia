-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:58:25.13026+00:00
-- url     : https://prove2.me/submissions/19badf95-8007-448b-b470-62a83b3b8126

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_02.hex_d0.Def_RNotes_PartI_Chapter09_Entry_9_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_1`

Title: False triangular series from a product ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.1, p. 227, eq. (9.3.1).
Follows from: `RNotes.PartI.Chapter09.Entry_9_3_1.identity` (hypotheses `‖q‖ < 1`, `‖a * q‖ < 1`), conclusion `RNotes.PartI.Chapter09.Entry_9_3_1.literalStatement a q`.
Difference: none visible in the identity itself (rnote's `-a * q`, `-a * q ^ 2` parse as the stub's `(-a) * q`, `(-a) * (q ^ 2)`).
Difference: the stub adds Summable of both sides; the right one is `RNotes.PartI.Chapter09.Entry_9_3_1.literalRightTerm_summable` (needs only `‖q‖ < 1`); the left one is not exported and follows from `RNotes.PartII.Chapter01.RogersFine.leftTerm_summable` at `(-a * q, -a * q ^ 2, q ^ 2, -a * q)` via `RNotes.PartI.Chapter09.Entry_9_3_1.leftTerm_eq`.
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * q) (q ^ 2) n) * (((-a) * q) ^ n)) / (qPoch ((-a) * (q ^ 2)) (q ^ 2) n))) ∧
    Summable (fun n : ℕ => (((-a) ^ n) * (q ^ ((n * (n + 1)) / 2)))) ∧
    (∑' n : ℕ, (((qPoch ((-a) * q) (q ^ 2) n) * (((-a) * q) ^ n)) / (qPoch ((-a) * (q ^ 2)) (q ^ 2) n))) = (∑' n : ℕ, (((-a) ^ n) * (q ^ ((n * (n + 1)) / 2)))) := by
  have hPoch (x r : ℂ) (n : ℕ) :
      qPoch x r n = RNotes.Upstream.finiteQPoch x r n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range x r n).symm
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [pow_two, norm_mul]
    calc
      ‖q‖ * ‖q‖ ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg q)
      _ < 1 := by simpa only [mul_one] using hq
  have haq2 : ‖-a * q ^ 2‖ < 1 := by
    rw [show -a * q ^ 2 = -(a * q) * q by ring, norm_mul, norm_neg]
    calc
      ‖a * q‖ * ‖q‖ ≤ ‖a * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact haq
  have hsource :
      RNotes.PartII.Chapter01.RogersFine.sourceDomain (q ^ 2) (-a * q) :=
    ⟨hq2, by rw [neg_mul, norm_neg]; exact haq⟩
  have hb : RNotes.PartII.Chapter01.RogersFine.DenominatorAdmissible
      (-a * q ^ 2) (q ^ 2) :=
    fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ haq2 hq2 n
  have hRF := RNotes.PartII.Chapter01.RogersFine.leftTerm_summable
    (-a * q) (-a * q ^ 2) (q ^ 2) (-a * q) hsource hb
  have hleft : Summable (fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_3_1.literalLeftTerm a q n) :=
    hRF.congr (RNotes.PartI.Chapter09.Entry_9_3_1.leftTerm_eq a q)
  have hright : Summable (fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_3_1.literalRightTerm a q n) :=
    RNotes.PartI.Chapter09.Entry_9_3_1.literalRightTerm_summable a q hq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_3_1.literalLeftTerm]
      using hleft
  · simpa only [RNotes.PartI.Chapter09.Entry_9_3_1.literalRightTerm]
      using hright
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_3_1.literalStatement,
      RNotes.PartI.Chapter09.Entry_9_3_1.literalLeftTerm,
      RNotes.PartI.Chapter09.Entry_9_3_1.literalRightTerm] using
      (RNotes.PartI.Chapter09.Entry_9_3_1.identity a q hq haq)
