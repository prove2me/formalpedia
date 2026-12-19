-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_welfare_add_min_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:25:10.715323+00:00
-- url     : https://prove2.me/submissions/80dc9a8f-1552-4650-8d2b-5616c5da89ca

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (hseq : I.IsSecondPriceSeq T β m x) :
    I.seqRevenue T m x ≤ I.seqWelfare T x +
      ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  obtain ⟨hT, h, hros⟩ := hseq
  have hterm : ∀ t ∈ Finset.Icc 1 T, ∀ i j,
      x t i j * I.highestOther (m t) i j ≤ I.M * (x t i j * I.val i j) := by
    intro t ht i j
    obtain ⟨hm, hx, htop, -⟩ := h t ht
    rcases (hx i j).1.lt_or_eq with hpos | h0
    · have hb : 0 ≤ I.bid (m t) i j := by
        unfold Instance.bid; exact mul_nonneg (by linarith [(hm i).1]) (hv i j)
      have hho : I.highestOther (m t) i j ≤ I.bid (m t) i j :=
        (Finset.fold_max_le _).2 ⟨hb, fun i' _ => htop i j hpos i'⟩
      have hbM : I.bid (m t) i j ≤ I.M * I.val i j := by
        unfold Instance.bid; exact mul_le_mul_of_nonneg_right (hm i).2 (hv i j)
      have := mul_le_mul_of_nonneg_left (hho.trans hbM) (hx i j).1
      linarith
    · rw [← h0]; simp
  set W : N → ℝ := fun i => (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j
    with hW
  set P : N → ℝ := fun i =>
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j with hP
  have hT0 : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  have hPM : ∀ i, P i ≤ I.M * W i := by
    intro i
    simp only [hP, hW]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hT0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm t ht i j
  have hPb : ∀ i, P i ≤ W i + β := fun i => by
    have := hros i
    simp only [hP, hW]
    linarith
  have hrev : I.seqRevenue T m x = ∑ i, P i := by
    simp only [hP, Instance.seqRevenue]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hwel : I.seqWelfare T x = ∑ i, W i := by
    simp only [hW, Instance.seqWelfare]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrev, hwel, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : P i - W i ≤ min β ((I.M - 1) * W i) :=
    le_min (by linarith [hPb i]) (by linarith [hPM i])
  linarith
