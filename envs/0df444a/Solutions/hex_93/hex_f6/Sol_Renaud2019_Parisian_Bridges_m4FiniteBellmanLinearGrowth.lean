-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteBellmanLinearGrowth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:48:07.210565+00:00
-- url     : https://prove2.me/submissions/d67e3c7c-82ad-4631-b109-f2e550253071

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- A finite-payments Bellman step preserves a finite linear funding
bound. Only the positive part of the one-step increment is needed. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X)
    (w : ℝ → Ω → ℝ≥0∞) (hw : ∀ z ω, w z ω ≤ 1) (V : ℝ → ℝ≥0∞)
    (c K : ℝ≥0∞) (hV : ∀ z, V z ≤ c*ENNReal.ofReal (max 0 z)+K)
    (x : ℝ) :
    (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x),
      ENNReal.ofReal d + (∫⁻ ω, w (x-d) ω*V (x-d+X ω) ∂P))
    ≤ (c+1)*ENNReal.ofReal (max 0 x) + (K+c*(∫⁻ ω, ENNReal.ofReal (max 0 (X ω)) ∂P)) := by
  let a := ENNReal.ofReal (max 0 x)
  let Y (ω : Ω) := ENNReal.ofReal (max 0 (X ω))
  have hY : Measurable Y := (measurable_const.max hX).ennreal_ofReal
  apply iSup_le
  intro d
  apply iSup_le
  intro hd
  have hD : ENNReal.ofReal d ≤ a := ENNReal.ofReal_le_ofReal hd.2
  have hW (ω : Ω) : w (x-d) ω*V (x-d+X ω) ≤ (c*a+K)+c*Y ω := by
    have H : max 0 (x-d+X ω) ≤ max 0 x + max 0 (X ω) := by
      apply max_le
      · positivity
      have hx : x ≤ max 0 x := le_max_right _ _
      have hω : X ω ≤ max 0 (X ω) := le_max_right _ _
      linarith only [hx,hω,hd.1]
    have h : ENNReal.ofReal (max 0 (x-d+X ω)) ≤ a+Y ω := by
      rw [←ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
      exact ENNReal.ofReal_le_ofReal H
    calc
      _ ≤ 1*V (x-d+X ω) := mul_le_mul_left (hw _ _) _
      _ ≤ c*ENNReal.ofReal (max 0 (x-d+X ω))+K := by simpa only [one_mul] using hV _
      _ ≤ c*(a+Y ω)+K := by gcongr
      _ = (c*a+K)+c*Y ω := by rw [mul_add]; ac_rfl
  have hC : (∫⁻ ω, w (x-d) ω*V (x-d+X ω) ∂P) ≤ (c*a+K)+c*(∫⁻ ω, Y ω ∂P) := by
    refine (lintegral_mono hW).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hY]
  calc
    _ ≤ a+((c*a+K)+c*(∫⁻ ω, Y ω ∂P)) := by gcongr
    _ = _ := by change _ = (c+1)*a + (K+c*(∫⁻ ω, Y ω ∂P)); rw [add_mul,one_mul]; ac_rfl
