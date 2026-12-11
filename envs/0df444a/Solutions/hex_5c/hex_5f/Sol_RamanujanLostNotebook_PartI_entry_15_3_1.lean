-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:13:14.220081+00:00
-- url     : https://prove2.me/submissions/6a90883f-ec1d-4b58-9d8d-4c6b94516156

import Definitions.hex_8c.hex_78.Def_RamanujanLostNotebook_PartI_ch15_ch15Q
import Definitions.hex_1e.hex_03.Def_RamanujanLostNotebook_PartI_ch15_ch15R
import Definitions.hex_4a.hex_ec.Def_RNotes_PartI_Chapter15_Entry_15_3_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_3_1`

Title: An Eisenstein integral and logarithm.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.3.1, p. 330, unnumbered.
Follows from: `RNotes.PartI.Chapter15.Entry_15_3_1.entry_15_3_1 (q : ℝ) : RNotes.PartI.Chapter15.entry_15_3_1 q`, statement def `RNotes.PartI.Chapter15.entry_15_3_1` in `RNotes/PartI/Chapter15/Statements.lean` (hypothesis `0 < q ∧ q < 1`).
Difference: the node adds an `IntervalIntegrable` conjunct for `√Q(t) / t` on `[e^(-2π), q]`; the rnote statement has none, and its derivative lemmas are private, so integrability must be reproved.
Difference: rnote `eisensteinQ`/`eisensteinR` versus platform `ch15Q`/`ch15R`: same series; casts differ (`(n + 1 : ℝ)` versus `((n + 1 : ℕ) : ℝ)`) and R is written `1 - 504 * ∑'` versus `1 + (-504) * ∑'`.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt (ch15Q t) / t)
      volume (Real.exp (-2 * Real.pi)) q ∧
    (∫ t in (Real.exp (-2 * Real.pi))..q, Real.sqrt (ch15Q t) / t) =
      Real.log ((Real.rpow (ch15Q q) (3 / 2 : ℝ) - ch15R q) /
        (Real.rpow (ch15Q q) (3 / 2 : ℝ) + ch15R q)) := by
  have hQ (t : ℝ) : ch15Q t = RNotes.PartI.Chapter15.eisensteinQ t := by
    simp only [ch15Q, RNotes.PartI.Chapter15.eisensteinQ,
      Nat.cast_add, Nat.cast_one]
  have hR (t : ℝ) : ch15R t = RNotes.PartI.Chapter15.eisensteinR t := by
    simp only [ch15R, RNotes.PartI.Chapter15.eisensteinR,
      Nat.cast_add, Nat.cast_one, neg_mul, sub_eq_add_neg]
  simp only [hQ, hR]
  have hq : RNotes.PartI.Chapter15.domain q := ⟨hq0, hq1⟩
  have he := RNotes.PartI.Chapter15.Entry_15_3_1.entry_15_3_1 q
  unfold RNotes.PartI.Chapter15.entry_15_3_1 at he
  exact ⟨RNotes.PartI.Chapter15.Entry_15_3_1.integrable_sqrt_Q_div q hq,
    he hq⟩
