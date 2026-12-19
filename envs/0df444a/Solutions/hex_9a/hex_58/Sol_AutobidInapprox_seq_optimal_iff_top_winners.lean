-- Prove2me | solution 1 for AutobidInapprox.seq_optimal_iff_top_winners
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:37.353485+00:00
-- url     : https://prove2.me/submissions/56513cba-5132-4679-92ba-db2384c74bd3

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f5.hex_36.Thm_AutobidInapprox_seq_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (T : ℕ) (hT : 1 ≤ T) (x : ℕ → N → S → ℝ)
    (hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t)) :
    I.seqWelfare T x = I.optAllocWelfare ↔
      ∀ t ∈ Finset.Icc 1 T, ∀ i j, 0 < x t i j →
        I.val i j = Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
  have hloss := seq_welfare_loss_eq I T hT x hx
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set vb : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
  have hle : ∀ i j, I.val i j ≤ vb j := fun i j =>
    Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
  have hterm : ∀ t ∈ Finset.Icc 1 T, ∀ j i, 0 ≤ x t i j * (vb j - I.val i j) :=
    fun t ht j i => mul_nonneg ((hx t ht).1 i j).1 (by linarith [hle i j])
  have hinner : ∀ t ∈ Finset.Icc 1 T, ∀ j, 0 ≤ ∑ i, x t i j * (vb j - I.val i j) :=
    fun t ht j => Finset.sum_nonneg fun i _ => hterm t ht j i
  have hround : ∀ t ∈ Finset.Icc 1 T, 0 ≤ ∑ j, ∑ i, x t i j * (vb j - I.val i j) :=
    fun t ht => Finset.sum_nonneg fun j _ => hinner t ht j
  constructor
  · intro heq t ht i j hpos
    have h0 : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i, x t i j * (vb j - I.val i j) = 0 := by
      rw [← hloss]; linarith
    have h0' : ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i, x t i j * (vb j - I.val i j) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exfalso; have : (0 : ℝ) < 1 / T := by positivity
        linarith
      · exact h
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hround).1 h0' t ht
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hinner t ht j).1 ht0 j
      (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm t ht j i).1 hj i
      (Finset.mem_univ _)
    rcases mul_eq_zero.1 hij with h | h
    · linarith
    · linarith
  · intro htop
    have h0 : ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i, x t i j * (vb j - I.val i j) = 0 := by
      refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun i _ => ?_
      rcases ((hx t ht).1 i j).1.lt_or_eq with hpos | hz
      · rw [htop t ht i j hpos]; simp [hvb]
      · rw [← hz, zero_mul]
    rw [h0, mul_zero] at hloss
    linarith
