-- Prove2me | solution 1 for KallMayerSLP.GenConcave.gammaConcave_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:33:20.126075+00:00
-- url     : https://prove2.me/submissions/76b538e3-ab1d-45e5-b7af-f3d9277a1840

import Mathlib
import Definitions.hex_ca.hex_43.Def_KallMayerSLP_GenConcave_IsGammaConcaveFun
import Theorems.hex_f5.hex_96.Thm_KallMayerSLP_GenConcave_genMean_monotone

open KallMayerSLP.GenConcave

theorem solution {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → IsGammaConcaveFun γ₂ f → IsGammaConcaveFun γ₁ f) ∧
    (∀ γ : EReal, IsGammaConcaveFun γ f → QuasiconcaveOn ℝ Set.univ f) := by
  have part1 : ∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → IsGammaConcaveFun γ₂ f → IsGammaConcaveFun γ₁ f := by
    intro γ₁ γ₂ h hf
    refine ⟨hf.1, fun x y lam hlam => ?_⟩
    exact (genMean_monotone.1 γ₁ γ₂ h lam hlam (f x) (f y) (hf.1 x) (hf.1 y)).trans
      (hf.2 x y lam hlam)
  refine ⟨part1, fun γ hf => ?_⟩
  have hbot : IsGammaConcaveFun ⊥ f := by
    rcases eq_or_ne γ ⊥ with h | h
    · exact h ▸ hf
    · exact part1 ⊥ γ (bot_lt_iff_ne_bot.2 h) hf
  intro r x hx y hy a b ha hb hab
  refine ⟨Set.mem_univ _, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hmain := hbot.2 x y a ⟨ha, by linarith⟩
  by_cases hr : r ≤ 0
  · exact hr.trans (hbot.1 _)
  push Not at hr
  have hx' : r ≤ f x := hx.2
  have hy' : r ≤ f y := hy.2
  have hfx : 0 < f x := hr.trans_le hx'
  have hfy : 0 < f y := hr.trans_le hy'
  have hne : f x * f y ≠ 0 := (mul_pos hfx hfy).ne'
  have : genMean ⊥ a (f x) (f y) = min (f x) (f y) := by
    unfold genMean; rw [if_neg hne, if_pos rfl]
  rw [this] at hmain
  exact (le_min hx' hy').trans hmain
