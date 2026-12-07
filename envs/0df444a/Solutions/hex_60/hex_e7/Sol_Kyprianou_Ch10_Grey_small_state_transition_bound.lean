-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.small_state_transition_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:59:41.143112+00:00
-- url     : https://prove2.me/submissions/f65e46b7-2738-42b2-acff-4dacaf4e7df7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : ℝ → Time → ℝ) (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (x t δ : Time) (hu : 0 ≤ u (t : ℝ) 1) :
    ENNReal.ofReal (1 - Real.exp (-(δ : ℝ))) *
      transition Y t x (Ici (δ : Mass)) ≤ ENNReal.ofReal (u (t : ℝ) 1 * (x : ℝ)) := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  let g := fun w => expNegMass 1 (Y.process t w)
  let E := {w | (δ : Mass) ≤ Y.process t w}
  let c := ENNReal.ofReal (1 - Real.exp (-(δ : ℝ)))
  have hE : MeasurableSet E := measurableSet_le measurable_const (Y.measurable_coordinate t)
  have htr : transition Y t x (Ici (δ : Mass)) = Y.law x E := by
    rw [transition, Measure.map_apply (Y.measurable_coordinate t) measurableSet_Ici]
    rfl
  have hg : Measurable g := by
    change Measurable (expNegMass 1 ∘ Y.process t)
    apply Measurable.comp _ (Y.measurable_coordinate t)
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hle (w : Ω) : g w ≤ 1 := by
    unfold g expNegMass
    by_cases hw : Y.process t w = ⊤
    · simp [hw]
    · simp only [hw,if_false,NNReal.coe_one,one_mul]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hc : c ≤ 1 := by
    dsimp [c]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(δ : ℝ))])
  have hc' (w : Ω) (hw : w ∈ E) : c ≤ 1 - g w := by
    by_cases htop : Y.process t w = ⊤
    · simpa [g,expNegMass,htop] using hc
    · have hδw : (δ : ℝ) ≤ (Y.process t w).toReal := by
        rw [← ENNReal.coe_toReal]
        exact ENNReal.toReal_mono htop hw
      have h := Real.exp_le_exp.mpr (neg_le_neg hδw)
      simp only [g,expNegMass,htop,if_false,NNReal.coe_one,one_mul]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left h 1)
  have hfin : (∫⁻ w, g w ∂Y.law x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using
      (lintegral_mono (μ := Y.law x) (g := fun _ => (1 : Mass)) hle))
  rw [htr]
  calc
    c * Y.law x E = ∫⁻ w, E.indicator (fun _ => c) w ∂Y.law x := by
      rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ w, (1 : Mass) - g w ∂Y.law x := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ E
      · simpa only [indicator_of_mem hw] using hc' w hw
      · simp [hw]
    _ = 1 - expNegMass (Real.toNNReal (u (t : ℝ) 1)) (x : Mass) := by
      rw [lintegral_sub hg hfin (Eventually.of_forall hle)]
      change (∫⁻ _ : Ω, (1 : Mass) ∂Y.law x) - laplace Y x t 1 = _
      simp [hL]
    _ ≤ _ := by
      simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal, Real.coe_toNNReal _ hu]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(u (t : ℝ) 1 * (x : ℝ)))])
