-- Prove2me | solution 1 for AutobidInapprox.responsive_mono_mu
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:23:10.472299+00:00
-- url     : https://prove2.me/submissions/32d5c644-a261-4bc0-80e3-f41a6e461020

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (α β μ μ' : ℝ) (hμ : μ ≤ μ') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsResponsive T α β μ m x) : I.IsResponsive T α β μ' m x := by
  have hle : ∀ i, I.msafe μ' i ≤ I.msafe μ i := fun i => by
    have hs0 : 0 ≤ sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} :=
      Real.sSup_nonneg fun y hy => by linarith [hy.1]
    show (1 - μ') * sSup _ ≤ (1 - μ) * sSup _
    exact mul_le_mul_of_nonneg_right (by linarith) hs0
  obtain ⟨hseq, hsafe, c, hc, hresp⟩ := h
  refine ⟨hseq, fun i t ht => (hle i).trans (hsafe i t ht), c, hc,
    fun s hs i t₁ ht₁ t₂ ht₂ hwin hratio => le_trans ?_ (hresp s hs i t₁ ht₁ t₂ ht₂ hwin hratio)⟩
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (hle i) ?_)
  have := mul_pos hc hs
  linarith
