-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_M_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:53:11.796808+00:00
-- url     : https://prove2.me/submissions/0a518b18-93b0-44a2-8767-594a61e8edca

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hv : ∀ i j, 0 ≤ I.val i j)
    (h : I.IsAuctionSeq T m x) :
    I.seqRevenue T m x ≤ I.M * I.seqWelfare T x := by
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
  unfold Instance.seqRevenue Instance.seqWelfare
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hterm t ht i j
