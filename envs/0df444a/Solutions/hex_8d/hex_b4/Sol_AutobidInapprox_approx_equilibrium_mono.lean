-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:11:59.689546+00:00
-- url     : https://prove2.me/submissions/4438b44e-9bc4-492a-acfc-162656f5eedf

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (β β' : ℝ) (hβ : β ≤ β') (m : N → ℝ) (x : N → S → ℝ)
    (h : I.IsApproxEquilibrium β m x) : I.IsApproxEquilibrium β' m x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hbid : ∀ i j, 0 ≤ I.bid m i j := fun i j => by
    unfold Instance.bid; exact mul_nonneg (by linarith [(h1 i).1]) (hv i j)
  have hP : ∀ i, 0 ≤ ∑ j, x i j * I.highestOther m i j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (h2 i j).1 (by
      unfold Instance.highestOther; exact (Finset.le_fold_max 0).2 (Or.inl le_rfl))
  refine ⟨h1, h2, fun i j hp i' => ?_, h4, fun i => ?_, fun i hne => ?_⟩
  · have := h3 i j hp i'
    have := mul_le_mul_of_nonneg_right (show 1 - β' ≤ 1 - β by linarith) (hbid i' j)
    linarith
  · have := h5 i
    have := mul_le_mul_of_nonneg_right (show 1 - β' ≤ 1 - β by linarith) (hP i)
    linarith
  · have := h6 i hne
    have := mul_le_mul_of_nonneg_right (show 1 + β ≤ 1 + β' by linarith) (hP i)
    linarith
