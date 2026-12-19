-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_le_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:55.571864+00:00
-- url     : https://prove2.me/submissions/771d1013-085b-4f7e-9295-816105ba8692

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsAuctionSeq T m x) :
    I.seqWelfare T x ≤ I.optAllocWelfare := by
  set W := {w | ∃ y, IsAllocation y ∧ w = I.welfare y} with hW
  have hbdd : BddAbove W := by
    refine ⟨∑ i, ∑ j, |I.val i j|, ?_⟩
    rintro w ⟨y, hy, rfl⟩
    unfold Instance.welfare
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h0 := (hy.1 i j).1
    have h1 := (hy.1 i j).2
    calc y i j * I.val i j ≤ |y i j * I.val i j| := le_abs_self _
      _ = y i j * |I.val i j| := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ 1 * |I.val i j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |I.val i j| := one_mul _
  have hround : ∀ t ∈ Finset.Icc 1 T, I.welfare (x t) ≤ I.optAllocWelfare := by
    intro t ht
    obtain ⟨-, hx, -, hfull⟩ := h t ht
    exact le_csSup hbdd ⟨x t, ⟨hx, hfull⟩, rfl⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  unfold Instance.seqWelfare
  rw [one_div, inv_mul_le_iff₀ hT0]
  calc ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j
      = ∑ t ∈ Finset.Icc 1 T, I.welfare (x t) := rfl
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, I.optAllocWelfare := Finset.sum_le_sum hround
    _ = T * I.optAllocWelfare := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
