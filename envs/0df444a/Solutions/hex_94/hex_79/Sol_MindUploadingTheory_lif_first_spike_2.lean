-- Prove2me | solution 2 for MindUploadingTheory.lif_first_spike
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T06:16:16.313859+00:00
-- url     : https://prove2.me/submissions/1ad0fbf9-cf4a-401c-8f56-5264630eac9c

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_24.hex_4f.Def_MUT_LIFVoltage

open MindUploadingTheory

theorem solution
    (τ equilibrium initial threshold : ℝ)
    (hτ : 0 < τ) (hi : initial < threshold) (he : threshold < equilibrium) :
    let T := τ * Real.log ((equilibrium - initial) / (equilibrium - threshold))
    0 < T ∧
    lifVoltage τ equilibrium initial T = threshold ∧
    (∀ t : ℝ, 0 ≤ t → t < T →
      lifVoltage τ equilibrium initial t < threshold) ∧
    (∀ t : ℝ, T < t → threshold < lifVoltage τ equilibrium initial t) := by
  intro T
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have ha : 0 < equilibrium - initial := by linarith
  have hb : 0 < equilibrium - threshold := by linarith
  have hr : 1 < (equilibrium - initial) / (equilibrium - threshold) := by
    rw [one_lt_div hb]; linarith
  have hlog : 0 < Real.log ((equilibrium - initial) / (equilibrium - threshold)) :=
    Real.log_pos hr
  have hTdef : T = τ * Real.log ((equilibrium - initial) / (equilibrium - threshold)) := rfl
  have hT : 0 < T := by rw [hTdef]; exact mul_pos hτ hlog
  have hc : Real.exp (-T / τ) = (equilibrium - threshold) / (equilibrium - initial) := by
    have e : -T / τ = -Real.log ((equilibrium - initial) / (equilibrium - threshold)) := by
      rw [hTdef]; field_simp
    rw [e, Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div]
  have key : (equilibrium - initial) * Real.exp (-T / τ) = equilibrium - threshold := by
    rw [hc]; field_simp
  have hV : ∀ t : ℝ, lifVoltage τ equilibrium initial t
      = equilibrium - (equilibrium - initial) * Real.exp (-t / τ) := by
    intro t; unfold lifVoltage; ring
  have hlt : ∀ t : ℝ, t < T → Real.exp (-T / τ) < Real.exp (-t / τ) := by
    intro t ht
    apply Real.exp_lt_exp.mpr
    have : -T / τ < -t / τ := by
      rw [div_lt_div_iff_of_pos_right hτ]; linarith
    exact this
  have hgt : ∀ t : ℝ, T < t → Real.exp (-t / τ) < Real.exp (-T / τ) := by
    intro t ht
    apply Real.exp_lt_exp.mpr
    have : -t / τ < -T / τ := by
      rw [div_lt_div_iff_of_pos_right hτ]; linarith
    exact this
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [hV]; linarith [key]
  · intro t _ htT
    rw [hV]
    have h1 := mul_lt_mul_of_pos_left (hlt t htT) ha
    linarith [key]
  · intro t htT
    rw [hV]
    have h1 := mul_lt_mul_of_pos_left (hgt t htT) ha
    linarith [key]
