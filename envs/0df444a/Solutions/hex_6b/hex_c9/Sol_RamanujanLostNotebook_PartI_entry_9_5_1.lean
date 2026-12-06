-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_5_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:58:48.269479+00:00
-- url     : https://prove2.me/submissions/ba8024aa-aecc-44ff-b586-62d54a2ce79c

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_5_1`

Title: Parameter companion with cubic square exponents.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.1, p. 237.
Follows from: `RNotes.PartI.Chapter09.Entry_9_5_1.identity` (hypotheses `printedDomain a q`, i.e. `‖q‖ < 1`, and `DenominatorAdmissible a q`), conclusion `RNotes.PartI.Chapter09.Entry_9_5_1.literalStatement a q`; the same theorem is re-exported as `RNotes.PartI.Chapter09.Entry_9_5_1_Proof.entry_9_5_1`. Summable conjuncts: `RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm_summable` (needs `DenominatorAdmissible`) and
`RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm_summable`.
Difference: rnote `DenominatorAdmissible a q` is `∀ n, finiteQPoch (-a * q) (q ^ 2) (n + 1) ≠ 0`; the stub assumes `∀ k, 1 + a * q ^ (2 * k + 1) ≠ 0`. These are equivalent (the product's factors are exactly `1 + a * q ^ (2 * k + 1)`), but the conversion must be proved.
Difference: the stub adds two Summable conjuncts that rnote proves as separate lemmas (above).
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (2 * k + 1) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * (n + 1)))) / (qPoch ((-a) * q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((a ^ (3 * n)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (a * (q ^ ((2 * n) + 1)))))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * (n + 1)))) / (qPoch ((-a) * q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((a ^ (3 * n)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (a * (q ^ ((2 * n) + 1)))))) := by
  have hPoch (x r : ℂ) (n : ℕ) :
      qPoch x r n = RNotes.Upstream.finiteQPoch x r n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range x r n).symm
  have hprefix (n : ℕ) :
      RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n ≠ 0 := by
    induction n with
    | zero =>
        rw [RNotes.Upstream.finiteQPoch_zero]
        exact one_ne_zero
    | succ n ih =>
        have hf : (1 : ℂ) - (-a * q) * (q ^ 2) ^ n =
            1 + a * q ^ (2 * n + 1) := by
          rw [show (-a * q) * (q ^ 2) ^ n =
            -(a * q * (q ^ 2) ^ n) by ring,
            RNotes.PartI.Chapter09.Entry_9_5_1.aq_squaredBase_pow a q n]
          ring
        rw [RNotes.Upstream.finiteQPoch_succ (-a * q) (q ^ 2) n, hf]
        exact mul_ne_zero ih (hden n)
  have hd : RNotes.PartI.Chapter09.Entry_9_5_1.DenominatorAdmissible a q :=
    fun n => hprefix (n + 1)
  have hdom : RNotes.PartI.Chapter09.Entry_9_5_1.printedDomain a q := hq
  have hL := RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm_summable a q hdom hd
  have hR := RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm_summable a q hdom
  refine ⟨?_, ?_, ?_⟩
  · simp only [hPoch]
    change Summable (RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm a q)
    exact hL
  · change Summable (RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm a q)
    exact hR
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_5_1.literalStatement,
      RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftSeries,
      RNotes.PartI.Chapter09.Entry_9_5_1.literalRightSeries,
      RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm,
      RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm] using
      (RNotes.PartI.Chapter09.Entry_9_5_1.identity a q hdom hd)
