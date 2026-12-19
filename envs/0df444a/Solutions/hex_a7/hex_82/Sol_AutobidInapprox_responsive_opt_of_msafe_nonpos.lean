-- Prove2me | solution 1 for AutobidInapprox.responsive_opt_of_msafe_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:45:41.034544+00:00
-- url     : https://prove2.me/submissions/bf8689d1-84e8-411a-907c-35b769e1d3fe

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_37.hex_d7.Thm_AutobidInapprox_seq_opt_welfare_eq_opt

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hms : ∀ i, I.msafe μ i ≤ 0) (T : ℕ) (hT : 1 ≤ T) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ m x, I.IsResponsive T α β μ m x ∧ I.seqWelfare T x = I.optAllocWelfare := by
  obtain ⟨⟨m, x, hseq, hW⟩, -⟩ := seq_opt_welfare_eq_opt I hv hM T hT β hβ
  refine ⟨m, x, ⟨hseq, fun i t ht => ?_, 1, one_pos, fun s hs i t₁ ht₁ t₂ ht₂ hlen _ => ?_⟩, hW⟩
  · have := ((hseq.2.1 t ht).1 i).1
    linarith [hms i]
  · have hpos : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
      have : (0 : ℝ) ≤ α * T := mul_nonneg hα (Nat.cast_nonneg _)
      linarith
    have hsum : 0 ≤ ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i := by
      refine Finset.sum_nonneg fun τ hτ => ?_
      have hτ' : τ ∈ Finset.Icc 1 T := by
        rw [Finset.mem_Icc] at hτ ht₂ ⊢; omega
      have := ((hseq.2.1 τ hτ').1 i).1
      linarith
    have hrhs : 0 ≤ (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i :=
      mul_nonneg (by positivity) hsum
    have hlhs : min I.M ((1 + 1 * s) * I.msafe μ i) ≤ 0 :=
      (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hms i))
    linarith
