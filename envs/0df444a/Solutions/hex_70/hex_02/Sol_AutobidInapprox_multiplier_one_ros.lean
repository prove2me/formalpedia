-- Prove2me | solution 1 for AutobidInapprox.multiplier_one_ros
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:56:36.978094+00:00
-- url     : https://prove2.me/submissions/05519217-db0b-45ae-b59e-e89cb7280919

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (T : ℕ)
    (h1 : ∀ t ∈ Finset.Icc 1 T, m t i = 1)
    (hx : ∀ t ∈ Finset.Icc 1 T, ∀ j, 0 ≤ x t i j)
    (htop : ∀ t ∈ Finset.Icc 1 T, ∀ j, 0 < x t i j → I.IsTopBid (m t) i j) :
    (∀ t ∈ Finset.Icc 1 T,
      ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j) ∧
    ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j := by
    intro t ht
    refine Finset.sum_le_sum fun j _ => ?_
    rcases (hx t ht j).lt_or_eq with hpos | hzero
    · refine mul_le_mul_of_nonneg_left ?_ (hx t ht j)
      unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hv i j, fun o _ => ?_⟩
      have := htop t ht j hpos o
      unfold Instance.bid at this
      rw [h1 t ht, one_mul] at this
      exact this
    · rw [← hzero, zero_mul, zero_mul]
  exact ⟨hround, Finset.sum_le_sum hround⟩
