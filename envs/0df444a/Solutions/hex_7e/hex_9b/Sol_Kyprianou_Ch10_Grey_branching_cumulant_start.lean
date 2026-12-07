-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_cumulant_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:17:44.904392+00:00
-- url     : https://prove2.me/submissions/bdecc21d-061a-4629-b9b6-67b1d68bb5c0

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
set_option autoImplicit false

private theorem population_laplace_at_zero_time {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x θ : Time) :
    laplace Y x 0 θ = expNegMass θ (x : Mass) := by
  letI := Y.probability x
  have hS : MeasurableSet {w | Y.process 0 w = (x : Mass)} :=
    measurableSet_eq_fun (Y.measurable_coordinate 0) measurable_const
  have hx := (mem_ae_iff_prob_eq_one hS).mpr (Y.starts_at x)
  unfold laplace
  calc
    _ = ∫⁻ _, expNegMass θ (x : Mass) ∂Y.law x := by
      apply lintegral_congr_ae
      filter_upwards [hx] with w hw
      change Y.process 0 w = (x : Mass) at hw
      rw [hw]
    _ = _ := by simp

private theorem population_laplace_right_continuous {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hC : HasCadlagPaths Y) (x t θ : Time) (hθ : 0 < θ) :
    Tendsto (fun s : Time => laplace Y x s θ) (nhdsWithin t (Ici t))
      (nhds (laplace Y x t θ)) := by
  letI := Y.probability x
  have hK := (positive_laplace_kernel_continuous θ hθ).1
  have hb (z : Mass) : expNegMass θ z ≤ 1 := by
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
  unfold laplace
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
    (Eventually.of_forall fun s => hK.measurable.comp (Y.measurable_coordinate s))
    (Eventually.of_forall fun s => Eventually.of_forall fun w => hb (Y.process s w))
    (by simp) ?_
  filter_upwards [hC x] with w hw
  exact hK.continuousAt.tendsto.comp (hw.1 t)

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hC : HasCadlagPaths Y) (u : Time → Time → Time) (hu : HasCumulant Y u) :
    (∀ θ, u 0 θ = θ) ∧
    (∀ θ, 0 < θ → Tendsto (fun t => u t θ) (nhds 0) (nhds θ)) := by
  let G := fun z : Mass => Real.toNNReal (-Real.log z.toReal)
  have hG (θ : Time) : G (expNegMass θ ((1 : Time) : Mass)) = θ := by
    simp [G, expNegMass, Real.exp_nonneg, Real.log_exp]
  have hEq (t θ : Time) : G (laplace Y 1 t θ) = u t θ := by
    rw [hu, hG]
  constructor
  · intro θ
    rw [← hEq, population_laplace_at_zero_time, hG]
  · intro θ hθ
    have ht := population_laplace_right_continuous Y hC 1 0 θ hθ
    rw [show Ici (0 : Time) = univ by ext; simp, nhdsWithin_univ, population_laplace_at_zero_time] at ht
    have hz : expNegMass θ ((1 : Time) : Mass) ≠ ⊤ := by simp [expNegMass]
    have hne : (expNegMass θ ((1 : Time) : Mass)).toReal ≠ 0 := by
      simp [expNegMass, Real.exp_nonneg]
    have hC' : ContinuousAt G (expNegMass θ ((1 : Time) : Mass)) :=
      continuous_real_toNNReal.continuousAt.comp
       (((Real.continuousAt_log hne).comp (ENNReal.continuousAt_toReal hz)).neg)
    have hh := hC'.tendsto.comp ht
    simpa only [Function.comp_def, hEq, hG] using hh
