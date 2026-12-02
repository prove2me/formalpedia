-- Prove2me | solution 1 for StrategicObfuscation.effort_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:18:21.820003+00:00
-- url     : https://prove2.me/submissions/279b33da-569e-42e3-990f-664cef2beda5

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_db.hex_94.Def_StrategicObfuscation_IsDetection
import Definitions.hex_88.hex_f2.Def_StrategicObfuscation_IsEffort

open Set

open StrategicObfuscation

private theorem zero_weight_effort (π : ℝ → ℝ → ℝ) (g α σ e : ℝ)
    (he : IsBestResponse π g α σ e) (hz : α * g = 0) : e = 0 := by
  have h := he.2 0 (le_refl 0)
  rw [hz] at h
  simp only [zero_mul, sub_zero, zero_sub] at h
  exact le_antisymm (by linarith) he.1

private theorem weight_effort_mono (p : ℝ → ℝ) (c d e f : ℝ)
    (hc : 0 ≤ c) (hcd : c < d) (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (he : ∀ a, 0 ≤ a → c * (1 - p a) - a ≤ c * (1 - p e) - e)
    (hf : ∀ a, 0 ≤ a → d * (1 - p a) - a ≤ d * (1 - p f) - f) : e ≤ f := by
  by_contra h
  have hfe : f < e := lt_of_not_ge h
  have h1 := he f hf0
  have h2 := hf e he0
  have hp : p e < p f := by
    by_contra hle
    have hmul := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_gt hle))
    nlinarith
  have hmul := mul_pos (sub_pos.mpr hcd) (sub_pos.mpr hp)
  nlinarith

theorem solution {g : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hg : 0 < g) (hπ : IsDetection π) (hE : IsEffort π g E) :
    (∀ σ ∈ Icc (0 : ℝ) 1, E 0 σ = 0) ∧
    (∀ α ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ e, IsBestResponse π 0 α σ e → e = 0) ∧
    (∀ α ∈ Icc (0 : ℝ) 1, ∀ α' ∈ Icc (0 : ℝ) 1, α < α' →
      ∀ σ ∈ Icc (0 : ℝ) 1, E α σ ≤ E α' σ) ∧
    (∀ α ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, σ < σ' →
      E α σ ≤ E α σ') ∧
    (∀ g₁ g₂ : ℝ, 0 ≤ g₁ → g₁ < g₂ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ e₁ e₂,
      IsBestResponse π g₁ α σ e₁ → IsBestResponse π g₂ α σ e₂ → e₁ ≤ e₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    exact zero_weight_effort π g 0 σ (E 0 σ) (hE 0 (by simp) σ hσ) (zero_mul _)
  · intro α hα σ hσ e he
    exact zero_weight_effort π 0 α σ e he (mul_zero _)
  · intro α hα α' hα' haa σ hσ
    have he := hE α hα σ hσ
    have hf := hE α' hα' σ hσ
    exact weight_effort_mono (π σ) (α * g) (α' * g) _ _
      (mul_nonneg hα.1 hg.le) (mul_lt_mul_of_pos_right haa hg)
      he.1 hf.1 he.2 hf.2
  · intro α hα σ hσ σ' hσ' hss
    have he := hE α hα σ hσ
    have hf := hE α hα σ' hσ'
    by_cases ha : α = 0
    · have hz := zero_weight_effort π g α σ (E α σ) he (by simp [ha])
      rw [hz]
      exact hf.1
    have ha0 : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm ha)
    have hc : 0 < α * g := mul_pos ha0 hg
    by_contra h
    have hfe : E α σ' < E α σ := lt_of_not_ge h
    have h1 := he.2 (E α σ') hf.1
    have h2 := hf.2 (E α σ) he.1
    have hp : π σ (E α σ) < π σ (E α σ') := by
      by_contra hle
      have hmul := mul_nonpos_of_nonneg_of_nonpos hc.le
        (sub_nonpos.mpr (le_of_not_gt hle))
      nlinarith
    have hs := hπ.submodular_strict σ hσ σ' hσ' hss (E α σ') (E α σ) hf.1 hfe hp
    have hmul := mul_lt_mul_of_pos_left hs hc
    nlinarith
  · intro g₁ g₂ hg₁ hg₁₂ α hα σ hσ e₁ e₂ he hf
    by_cases ha : α = 0
    · have hz := zero_weight_effort π g₁ α σ e₁ he (by simp [ha])
      rw [hz]
      exact hf.1
    have ha0 : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm ha)
    exact weight_effort_mono (π σ) (α * g₁) (α * g₂) e₁ e₂
      (mul_nonneg hα.1 hg₁) (mul_lt_mul_of_pos_left hg₁₂ ha0)
      he.1 hf.1 he.2 hf.2
