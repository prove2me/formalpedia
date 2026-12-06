-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:58:02.066837+00:00
-- url     : https://prove2.me/submissions/38f6714a-042f-4704-bd36-2444609a7f5e

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_ed.hex_9a.Def_RNotes_PartI_Chapter09_Entry_9_2_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_4`

Title: Alternating square-exponent transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.4, p. 225, eq. (9.2.6).
Follows from: `RNotes.PartI.Chapter09.Entry_9_2_4.identity` (hypotheses `‖q‖ < 1`, `‖a * q‖ < 1`), conclusion `RNotes.PartI.Chapter09.Entry_9_2_4.literalStatement a q`.
Difference: rnote's left exponent is `q ^ (n ^ 2)`; the stub writes `q ^ (n * n)`.
Difference: the stub adds Summable of the left summand (rnote `RNotes.PartI.Chapter09.Entry_9_2_4.literalLeftTerm_summable`, needs only `‖q‖ < 1`) and of the shifted inner summand, which rnote proves only inside `identity` (as `Summable (literalInnerTerm a q)` from `RNotes.PartII.Chapter01.RogersFine.leftTerm_summable` with `leftTerm_eq`); shift it with `summable_nat_add_iff`.
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * n))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 2) n))) ∧
    Summable (fun n : ℕ => (((a ^ (n + 1)) * (q ^ (n + 1))) / (qPoch ((-a) * q) q (n + 1)))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * n))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 2) n))) = (1 - (a * (∑' n : ℕ, (((a ^ (n + 1)) * (q ^ (n + 1))) / (qPoch ((-a) * q) q (n + 1)))))) := by
  have hPoch (x r : ℂ) (n : ℕ) :
      qPoch x r n = RNotes.Upstream.finiteQPoch x r n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range x r n).symm
  have hb : RNotes.PartII.Chapter01.RogersFine.DenominatorAdmissible (-a * q) q := by
    intro n
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by rw [neg_mul, norm_neg]; exact haq) hq n
  have hRF := RNotes.PartII.Chapter01.RogersFine.leftTerm_summable
    0 (-a * q) q (a * q) ⟨hq, haq⟩ hb
  have hinner :
      Summable (RNotes.PartI.Chapter09.Entry_9_2_4.literalInnerTerm a q) :=
    hRF.congr (RNotes.PartI.Chapter09.Entry_9_2_4.leftTerm_eq a q)
  have hshift :
      Summable (fun n : ℕ =>
        RNotes.PartI.Chapter09.Entry_9_2_4.literalInnerTerm a q (n + 1)) :=
    (summable_nat_add_iff 1).mpr hinner
  have hleft :
      Summable (fun n : ℕ =>
        RNotes.PartI.Chapter09.Entry_9_2_4.literalLeftTerm a q n) :=
    RNotes.PartI.Chapter09.Entry_9_2_4.literalLeftTerm_summable a q hq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_2_4.literalLeftTerm,
      pow_two] using hleft
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_2_4.literalInnerTerm]
      using hshift
  · simpa only [hPoch, RNotes.PartI.Chapter09.Entry_9_2_4.literalStatement,
      RNotes.PartI.Chapter09.Entry_9_2_4.literalLeftTerm,
      RNotes.PartI.Chapter09.Entry_9_2_4.literalInnerTerm, pow_two] using
      (RNotes.PartI.Chapter09.Entry_9_2_4.identity a q hq haq)
