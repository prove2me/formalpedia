-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:07.496731+00:00
-- url     : https://prove2.me/submissions/a11abeb5-46e4-422c-8738-7aa8f7f320d6

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_6`

Title: Reciprocal psi series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.6, p. 84.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_6.identity`. rnote proves 1/psi(q) = sum (-1)^n (q;q^2)_n q^(n^2)/(q^2;q^2)_n^2 for ‖q‖<1 (it reuses the earlier Chapter 1 entry with the equality reversed), together with psi q <> 0 (`Entry_4_2_6.psi_ne_zero`). The summand is identical to the node's. Summability is not stated separately but follows: the tsum equals 1/psi, which is nonzero, and a tsum of a non-summable family is 0.
Difference: rnote states tsum equality `1 / psi q = rightSeries q`; node states HasSum, which needs a summability step (derivable from tsum <> 0).
Difference: rnote's psi q is the sum of q^(RNotesQseries.triangular n) (equal to n(n+1)/2), and rnote's ramanujanTheta (RNotes.ramanujanTheta, Foundation) uses the same Int.toNat exponent form as the platform.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / (qPoch (q ^ 2) (q ^ 2) n) ^ 2)
      (1 / thetaPsi q) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hpsi : thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
    rfl
  have hne : thetaPsi q ≠ 0 := by
    rw [hpsi]
    exact RNotes.PartII.Chapter04.Entry_4_2_6.psi_ne_zero q hq
  have hid := RNotes.PartII.Chapter04.Entry_4_2_6.identity q hq
  have hne' : RNotes.PartII.Chapter04.Entry_4_2_6.rightSeries q ≠ 0 := by
    rw [← hid]
    exact one_div_ne_zero hne
  have hsum : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_6.rightTerm q n) := by
    by_contra h
    exact hne' (tsum_eq_zero_of_not_summable h)
  refine ⟨hne, ?_⟩
  have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_6.rightTerm q n)
      (RNotes.PartII.Chapter04.Entry_4_2_6.rightSeries q) := hsum.hasSum
  convert hhas using 1
  · ext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_6.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
      hqPoch_prod]
  · rw [← hid, hpsi]
