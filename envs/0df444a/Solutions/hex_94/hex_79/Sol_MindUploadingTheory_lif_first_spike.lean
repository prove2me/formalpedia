-- Prove2me | solution 1 for MindUploadingTheory.lif_first_spike
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T05:05:27.148307+00:00
-- url     : https://prove2.me/submissions/aee28ce4-8c70-418f-a35d-a27d8db91bb8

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
  have ha : 0 < equilibrium - initial := by linarith
  have hb : 0 < equilibrium - threshold := by linarith
  have hab : 1 < (equilibrium - initial) / (equilibrium - threshold) := by
    rw [one_lt_div hb]; linarith
  have hT : 0 < T := mul_pos hτ (Real.log_pos hab)
  -- exp (T/τ) = a/b
  have hexpT : Real.exp (T / τ) = (equilibrium - initial) / (equilibrium - threshold) := by
    have : T / τ = Real.log ((equilibrium - initial) / (equilibrium - threshold)) := by
      simp only [T]; field_simp
    rw [this, Real.exp_log (by positivity)]
  -- key rewriting of the trajectory
  have key : ∀ t, lifVoltage τ equilibrium initial t
      = equilibrium - (equilibrium - threshold) * Real.exp ((T - t) / τ) := by
    intro t
    have hsplit : Real.exp ((T - t) / τ) = Real.exp (T / τ) * Real.exp (-t / τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, hexpT]
    unfold lifVoltage
    field_simp
    ring
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [key]; simp
  · intro t _ ht
    rw [key]
    have : 1 < Real.exp ((T - t) / τ) := Real.one_lt_exp_iff.mpr (div_pos (by linarith) hτ)
    nlinarith
  · intro t ht
    rw [key]
    have : Real.exp ((T - t) / τ) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hτ)
    nlinarith
