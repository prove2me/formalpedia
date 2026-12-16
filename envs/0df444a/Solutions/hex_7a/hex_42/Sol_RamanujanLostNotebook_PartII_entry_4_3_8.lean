-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:30:43.872734+00:00
-- url     : https://prove2.me/submissions/d9412f9b-3926-475d-949b-12290836b146

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_dc.hex_03.Def_RNotes_PartII_Chapter04_Entry_4_3_8
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_8`

Title: Cleared negative-product Bailey identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.8, p. 93, eq. (4.3.4).
Follows from: `RNotes.PartII.Chapter04.Entry_4_3_8.correctedIdentity`. rnote proves clearedLeftSeries a q = clearedRightSeries a q for all complex a and ‖q‖<1. clearedLeftTerm = (-1)^n a^(2n) q^(n(n+1)) (-a q^(2n+1);q)_inf (denominatorTail a q (2n)) and clearedRightTerm = (-q;q)_n (1 - a^2 q^(4n+2)) a^(3n) q^(n(5n+1)/2) (-a q^(n+1);q)_inf, which are exactly the node's summands. Summability: `Entry_4_3_8.clearedLeftTerm_summable` and
`Entry_4_3_8.clearedRightTerm_summable` (both for ‖q‖<1, no hypothesis on a). The node is correctedIdentity combined with those two summability lemmas.
Difference: rnote states tsum equality; node states Summable (left) and HasSum (right) (immediate from the two summability lemmas).
Difference: denominatorTail a q n is qPochhammerInfinity (-a q q^n) q, i.e. node's qPochInf (-a q^(n+1)) q (and for n replaced by 2n the left tail); the translation is by unfolding.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q) ∧
    HasSum (fun n : ℕ =>
      qPoch (-q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) * q ^ (n * (5 * n + 1) / 2) * qPochInf (-a * q ^ (n + 1)) q)
      ((∑' n : ℕ,
        (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_8.clearedLeftTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_3_8.clearedLeftTerm_summable a q hq
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_8.clearedRightTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_3_8.clearedRightTerm_summable a q hq
  have hid := RNotes.PartII.Chapter04.Entry_4_3_8.correctedIdentity a q hq
  refine ⟨?_, ?_⟩
  · convert hleft using 1
    funext n
    simp only [RNotes.PartII.Chapter04.Entry_4_3_8.clearedLeftTerm,
      RNotes.PartII.Chapter04.Entry_4_3_8.negativeTail,
      RNotes.PartII.Chapter04.Entry_4_2_16.denominatorTail,
      qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    congr 1
    ring
  · have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_8.clearedRightTerm a q n)
        (RNotes.PartII.Chapter04.Entry_4_3_8.clearedRightSeries a q) := hright.hasSum
    convert hhas using 1
    · funext n
      simp only [RNotes.PartII.Chapter04.Entry_4_3_8.clearedRightTerm,
        RNotes.PartII.Chapter04.Entry_4_3_8.negativeTail,
        RNotes.PartII.Chapter04.Entry_4_2_16.denominatorTail,
        qPoch, qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
        RNotes.Upstream.finiteQPoch, hqPoch_prod]
      congr 2
      ring
    · rw [← hid]
      simp only [RNotes.PartII.Chapter04.Entry_4_3_8.clearedLeftSeries,
        RNotes.PartII.Chapter04.Entry_4_3_8.clearedLeftTerm,
        RNotes.PartII.Chapter04.Entry_4_3_8.negativeTail,
        RNotes.PartII.Chapter04.Entry_4_2_16.denominatorTail,
        qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
      congr 1
      ring
