-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:30:53.719126+00:00
-- url     : https://prove2.me/submissions/b6768a56-2afb-4200-a93d-f9c9d136fbba

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_73.hex_52.Def_RNotes_PartII_Chapter04_Entry_4_3_9
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_9`

Title: Corrected Rogers-Sills transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.9, p. 94.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_9.correctedIdentity`. rnote proves the denominator-cleared corrected identity for all complex a and ‖q‖<1: clearedLeftSeries a q = rightSeries a q, where clearedLeftTerm = a^n q^(n^2) (aq;q^2)_inf (a q^(2n+2);q^2)_inf/(q;q)_n and rightTerm is the node's summand ((-1)^n (aq;q^2)_n (1 - a^2 q^(8n+2)) a^(3n) q^(7n^2)/(q^2;q^2)_n; `Entry_4_3_9.rightTerm_summable` for all a). So (aq;q^2)_inf * sum(node
left) = sum(right) follows from tsum_mul_left. Gap: the node's Summable conjunct for the left series a^n q^(n^2) (a q^(2n+2);q^2)_inf/(q;q)_n at every a: rnote only exports `correctedLeftTerm_summable` (denominator form, needs (a q^2;q^2)_n nonzero) and the cleared left term still carries the factor (aq;q^2)_inf. rnote also notes that the printed display with (aq;q^2)_n in the left denominator is false; the node already uses the corrected form.
Difference: node's Summable conjunct for the left series at all a is not given by rnote (needs a small new majorant bound).
Difference: rnote's prefactor (aq;q^2)_inf sits inside each cleared left term; the node has it outside (same by tsum_mul_left).
Difference: The node's prefactor is written qPochInf (a*q) (q^2), which equals rnote's oddInfinity a q.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * (1 - a ^ 2 * q ^ (8 * n + 2)) * a ^ (3 * n) * q ^ (7 * n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      ((qPochInf (a * q) (q ^ 2)) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)) := by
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
  have hqPochInf_eq : ∀ (x y : ℂ),
      qPochInf x y = RNotes.qPochhammerInfinity x y := by
    intro x y
    simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  have hleft : Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) := by
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    let R : ℝ := ‖a‖ + 1
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨Ct, hCt0, hCt⟩ :=
      RNotes.PartII.Chapter04.Entry_4_2_16.exists_denominatorTail_norm_bound (q ^ 2) hq2 R hR0
    have hEuler : qPochInf q q ≠ 0 := by
      rw [hqPochInf_eq]
      exact RNotes.eulerPochhammerInfinity_ne_zero q hq
    obtain ⟨Cq, hCq⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
    have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
    let K : ℝ := R
    have hK0 : 0 ≤ K := hR0
    let D : ℝ := Ct * Cq
    have hD0 : 0 ≤ D := mul_nonneg hCt0 hCq0
    have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
      (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
    apply hmajor.of_norm_bounded
    intro n
    have haR : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    have hxpow : ‖a‖ ^ n ≤ K ^ n := by
      dsimp [K]; exact pow_le_pow_left₀ (norm_nonneg a) haR n
    have htail : ‖qPochInf (a * q ^ (2 * n + 2)) (q ^ 2)‖ ≤ Ct := by
      have h : qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) =
          RNotes.PartII.Chapter04.Entry_4_3_9.evenTail a q n := by
        rw [hqPochInf_eq]
        rfl
      rw [h, RNotes.PartII.Chapter04.Entry_4_3_9.evenTail_eq_denominatorTail]
      exact hCt (-a) (by simpa using haR) n
    have hqinv : ‖(qPoch q q n)⁻¹‖ ≤ Cq := by
      rw [hqPoch_eq]
      exact hCq n
    have h1 : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤ K ^ n * ‖q‖ ^ (n ^ 2) :=
      mul_le_mul_of_nonneg_right hxpow (pow_nonneg (norm_nonneg q) _)
    have h2 : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) *
          ‖qPochInf (a * q ^ (2 * n + 2)) (q ^ 2)‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) * Ct :=
      mul_le_mul h1 htail (norm_nonneg _)
        (mul_nonneg (pow_nonneg hK0 n) (pow_nonneg (norm_nonneg q) _))
    have h3 : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) *
          ‖qPochInf (a * q ^ (2 * n + 2)) (q ^ 2)‖ * ‖(qPoch q q n)⁻¹‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) * Ct * Cq :=
      mul_le_mul h2 hqinv (norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hK0 n) (pow_nonneg (norm_nonneg q) _)) hCt0)
    calc
      ‖a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n‖
          = ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) *
              ‖qPochInf (a * q ^ (2 * n + 2)) (q ^ 2)‖ * ‖(qPoch q q n)⁻¹‖ := by
            simp only [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      _ ≤ K ^ n * ‖q‖ ^ (n ^ 2) * Ct * Cq := h3
      _ = D * (K ^ n * ‖q ^ (n ^ 2)‖) := by
            dsimp [D]; rw [norm_pow]; ring
  have hright : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * (1 - a ^ 2 * q ^ (8 * n + 2)) * a ^ (3 * n) * q ^ (7 * n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    have h := RNotes.PartII.Chapter04.Entry_4_3_9.rightTerm_summable a q hq
    apply h.congr
    intro n
    simp only [hqPoch_eq, RNotes.PartII.Chapter04.Entry_4_3_9.rightTerm]
  refine ⟨hleft, ?_⟩
  have hcleared : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftTerm a q n) := by
    have h : (fun n : ℕ =>
        RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftTerm a q n) =
        (fun n : ℕ =>
          RNotes.PartII.Chapter04.Entry_4_3_9.oddInfinity a q *
            (a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)) := by
      funext n
      rw [hqPochInf_eq]
      simp only [hqPoch_eq]
      unfold RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftTerm
        RNotes.PartII.Chapter04.Entry_4_3_9.oddInfinity
        RNotes.PartII.Chapter04.Entry_4_3_9.evenTail
      ring
    rw [h]
    exact hleft.mul_left _
  have hclearedSeries : RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftSeries a q =
      qPochInf (a * q) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) := by
    unfold RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [hqPochInf_eq, hqPoch_eq]
    unfold RNotes.PartII.Chapter04.Entry_4_3_9.clearedLeftTerm
      RNotes.PartII.Chapter04.Entry_4_3_9.oddInfinity
      RNotes.PartII.Chapter04.Entry_4_3_9.evenTail
    ring
  have hrightHas : HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * (1 - a ^ 2 * q ^ (8 * n + 2)) * a ^ (3 * n) * q ^ (7 * n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      (RNotes.PartII.Chapter04.Entry_4_3_9.rightSeries a q) := by
    have h := hright.hasSum
    rw [RNotes.PartII.Chapter04.Entry_4_3_9.rightSeries]
    convert h using 1
    apply tsum_congr
    intro n
    simp only [hqPoch_eq, RNotes.PartII.Chapter04.Entry_4_3_9.rightTerm]
  have hcorrected := RNotes.PartII.Chapter04.Entry_4_3_9.correctedIdentity a q hq
  rw [← hcorrected, hclearedSeries] at hrightHas
  exact hrightHas
