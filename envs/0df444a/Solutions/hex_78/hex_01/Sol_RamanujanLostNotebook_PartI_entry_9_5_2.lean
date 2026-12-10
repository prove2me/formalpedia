-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T23:52:27.777304+00:00
-- url     : https://prove2.me/submissions/5b7c579b-16c5-4b5a-8baa-c9b31ff1bd2a

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_1a.hex_ee.Def_RNotes_P2M_PartI_entry_9_5_2_aux
import Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_5_2`

Title: Product numerator and alternating companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.2, p. 238.
Follows from: the homogeneous Rogers--Fine identity at `a = q`, `b = 0`, base `q^2`
(`RogersFine.identity`), with the right summand reduced in `entry_9_5_2_aux`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((qPoch q (q ^ 2) n) * (q ^ n))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1))))) ∧
    (∑' n : ℕ, ((qPoch q (q ^ 2) n) * (q ^ n))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1))))) := by
  have hp (a Q : ℂ) (n : ℕ) : qPoch a Q n = RNotes.Upstream.finiteQPoch a Q n := by
    induction n with
    | zero =>
        simp only [qPoch, Finset.range_zero, Finset.prod_empty,
          RNotes.Upstream.finiteQPoch_zero]
    | succ n ih =>
        rw [RNotes.Upstream.finiteQPoch_succ, ← ih]
        simp only [qPoch, Finset.prod_range_succ]
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdom : RogersFine.sourceDomain (q^2) q := ⟨hQ, hq⟩
  have hden : RogersFine.DenominatorAdmissible 0 (q^2) := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have hRF := RogersFine.identity q 0 (q^2) q hdom hden
  change (1 - q) * RogersFine.leftSeries q 0 (q^2) q =
    RogersFine.rightSeries q 0 (q^2) q at hRF
  have hm : (1 - q) ≠ 0 := by
    intro h
    have he : q = 1 := by linear_combination -h
    rw [he, norm_one] at hq
    exact lt_irrefl _ hq
  have hl : RogersFine.leftSeries q 0 (q^2) q =
      ∑' n : ℕ, qPoch q (q^2) n * q^n := by
    unfold RogersFine.leftSeries
    apply tsum_congr
    intro n
    simp [RogersFine.leftTerm, hp, Entry_1_3_2.finiteQPoch_zero_parameter]
  have hr : RogersFine.rightSeries q 0 (q^2) q =
      (1 - q) * (∑' n : ℕ, e952Theta q n) := by
    unfold RogersFine.rightSeries
    rw [← tsum_mul_left]
    exact tsum_congr (e952_RF_right q hq)
  rw [hl, hr] at hRF
  refine ⟨?_, ?_, ?_⟩
  · refine (RogersFine.leftTerm_summable q 0 (q^2) q hdom hden).congr ?_
    intro n
    simp [RogersFine.leftTerm, hp, Entry_1_3_2.finiteQPoch_zero_parameter]
  · have htheta : Summable (e952Theta q) :=
      (summable_mul_left_iff hm).mp
        ((RogersFine.rightTerm_summable q 0 (q^2) q hdom hden).congr
          (fun n => e952_RF_right q hq n))
    refine htheta.congr ?_
    intro n
    have hexp : 3*n^2+2*n = (3*n)*n + 2*n := by ring
    rw [e952Theta, hexp]
  · apply mul_left_cancel₀ hm at hRF
    refine hRF.trans ?_
    apply tsum_congr
    intro n
    have hexp : 3*n^2+2*n = (3*n)*n + 2*n := by ring
    rw [e952Theta, hexp]

