-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:20.21452+00:00
-- url     : https://prove2.me/submissions/bb48cbf1-f67c-4e54-87f0-230cb40f11cb

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_7b.hex_ff.Def_RNotes_PartI_Chapter11_Entry_11_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_5_1_b`

Title: False theta identity (11.5.4).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.5.1, p. 257, eq. (11.5.4).
Follows from: `RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part02` (module `RNotes.PartI.Chapter11.Entry_11_5_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_5_1.part02` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.5.4).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjunct `qPoch (q ^ (n + 1)) q (n + 1) ≠ 0` and a `Summable` conjunct for the right-hand series `∑' n, (-1) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))`; the rnote statement has neither.
Difference: rnote `poch` is the platform `qPoch` (same `Finset.range` product, name only).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ (n + 1)) q (n + 1) ≠ 0) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n * q ^ (n * (n + 3) / 2) / qPoch (q ^ (n + 1)) q (n + 1))
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))) := by
  have hpoch (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.PartI.Chapter11.poch a b n := by
    rfl
  have hfinite (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
    unfold qPoch
    exact (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have hden (n : ℕ) : qPoch (q ^ (n + 1)) q (n + 1) ≠ 0 := by
    rw [hfinite]
    apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ ?_ hq
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hshift (n : ℕ) :
      qPoch q q (n + (n + 1)) =
        qPoch q q n * qPoch (q ^ (n + 1)) q (n + 1) := by
    simp only [hfinite]
    simpa only [← pow_succ' q n] using
      RNotes.finiteQPoch_add q q n (n + 1)
  have hinv (n : ℕ) :
      (qPoch (q ^ (n + 1)) q (n + 1))⁻¹ =
        qPoch q q n * (qPoch q q (n + (n + 1)))⁻¹ := by
    have hp : qPoch q q n ≠ 0 := by
      rw [hfinite]
      exact RNotes.finiteEulerPochhammer_ne_zero q hq n
    calc
      _ = (qPoch (q ^ (n + 1)) q (n + 1))⁻¹ *
          (qPoch q q n * (qPoch q q n)⁻¹) := by
        rw [mul_inv_cancel₀ hp, mul_one]
      _ = _ := by rw [hshift, mul_inv_rev] <;> ring
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hright : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))) := by
    have hmajor : Summable (fun n : ℕ => (2 : ℝ) * ‖q‖ ^ n) :=
      hgeom.mul_left 2
    refine hmajor.of_norm_bounded ?_
    intro n
    have hp : ‖q‖ ^ (4 * n ^ 2 + 3 * n) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hb : ‖1 + q ^ (2 * n + 1)‖ ≤ 2 := by
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n + 1)‖ := norm_add_le _ _
        _ ≤ 2 := by
          rw [norm_one, norm_pow]
          have h : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
          linarith only [h]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      _ ≤ ‖q‖ ^ n * 2 :=
        mul_le_mul hp hb (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = _ := mul_comm _ _
  have hleft : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n * q ^ (n * (n + 3) / 2) /
        qPoch (q ^ (n + 1)) q (n + 1)) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
        (-q) (q ^ 2) hq2
    obtain ⟨M, hM⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
    obtain ⟨N, hN⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        q q hq (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hnum (n : ℕ) : ‖qPoch (-q) (q ^ 2) n‖ ≤ C := by
      rw [hfinite]
      exact hC n
    have hD (n : ℕ) :
        ‖(qPoch (q ^ (n + 1)) q (n + 1))⁻¹‖ ≤ M * N := by
      rw [hinv, norm_mul]
      simp only [hfinite]
      exact mul_le_mul (hM n) (hN (n + (n + 1))) (norm_nonneg _) hM0
    have hmajor : Summable (fun n : ℕ => (C * (M * N)) * ‖q‖ ^ n) :=
      hgeom.mul_left (C * (M * N))
    refine hmajor.of_norm_bounded ?_
    intro n
    have he : n ≤ n * (n + 3) / 2 := by
      have hmul : n * 2 ≤ n * (n + 3) :=
        Nat.mul_le_mul_left n (by omega)
      omega
    have hp : ‖q‖ ^ (n * (n + 3) / 2) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le he
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    calc
      _ ≤ (C * ‖q‖ ^ n) * (M * N) :=
        mul_le_mul
          (mul_le_mul (hnum n) hp (pow_nonneg (norm_nonneg q) _) hC0)
          (hD n) (norm_nonneg _)
          (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
      _ = _ := by ring
  refine ⟨hden, hright, ?_⟩
  have ht : (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n *
        q ^ (n * (n + 3) / 2) / qPoch (q ^ (n + 1)) q (n + 1)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) *
        (1 + q ^ (2 * n + 1))) := by
    simp only [hpoch]
    exact RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part02 q hq
  rw [← ht]
  exact hleft.hasSum
