-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:50.74078+00:00
-- url     : https://prove2.me/submissions/479dc6c1-d181-43f6-ad10-53d03f7ea3fc

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q : ℝ) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    let B (t : ℝ) := Real.exp (-q*t-p*A t)
    (∀ t : ℝ, A t = ∫ s in (0:ℝ)..t,
      if 0 < s ∧ U s.toNNReal ω < 0 then (1:ℝ) else 0) ∧
    ∀ᵐ t : ℝ ∂volume, 0 < t →
      HasDerivAt B (-(q+(if U t.toNNReal ω < 0 then p else 0))*B t) t := by
  classical
  dsimp only
  let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
  let B (t : ℝ) := Real.exp (-q*t-p*A t)
  let S : Set ℝ := {s | 0 < s ∧ U s.toNNReal ω < 0}
  let g (s : ℝ) := if s ∈ S then (1:ℝ) else 0
  have hS : MeasurableSet S := measurableSet_Ioi.inter ((hU.comp measurable_real_toNNReal) measurableSet_Iio)
  have hg : Measurable g := Measurable.ite hS measurable_const measurable_const
  have hgb (s : ℝ) : g s ∈ Icc 0 1 := by
    by_cases hs : s ∈ S <;> simp [g,hs]
  have hL : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact Integrable.of_mem_Icc _ _ hg.aemeasurable (ae_of_all _ hgb)
  have hA (t : ℝ) : A t = ∫ s in (0:ℝ)..t, g s := by
    by_cases ht : 0 ≤ t
    · have hset : {s : ℝ | 0 < s ∧ s ≤ (t.toNNReal : ℝ) ∧ U s.toNNReal ω < 0} =
          S ∩ Ioc 0 t := by
        ext s; simp only [Real.coe_toNNReal _ ht,S,mem_ofPred_eq,mem_inter_iff,mem_Ioc]
        tauto
      rw [intervalIntegral.integral_of_le ht]
      change (volume {s : ℝ | 0 < s ∧ s ≤ (t.toNNReal : ℝ) ∧ U s.toNNReal ω < 0}).toReal =
        ∫ s in Ioc 0 t, g s
      have heg : g = S.indicator (1 : ℝ → ℝ) := by
        funext s
        by_cases hs : s ∈ S <;> simp [g,hs]
      rw [hset,heg,integral_indicator hS]
      simp only [Pi.one_apply,integral_const,smul_eq_mul,mul_one,Measure.real_def]
      rw [Measure.restrict_apply_univ,Measure.restrict_apply hS]
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have hAz : A t = 0 := by
        have hN : t.toNNReal = 0 := Real.toNNReal_eq_zero.mpr ht'
        have hset : {s : ℝ | 0 < s ∧ s ≤ (0:ℝ) ∧ U s.toNNReal ω < 0} = ∅ := by
          ext s; simp [show ¬ (0 < s ∧ s ≤ 0 ∧ U s.toNNReal ω < 0) from
            fun h => h.1.not_ge h.2.1]
        simp only [A,hN,negativeOccupation,NNReal.coe_zero,hset,measure_empty,ENNReal.toReal_zero]
      rw [hAz,intervalIntegral.integral_of_ge ht']
      have hJ : (∫ s in Ioc t 0,g s) = 0 := by
        calc
          _ = ∫ s in Ioc t 0, (0:ℝ) := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro s hs
            simp [g,S,not_lt.mpr hs.2]
          _ = _ := by simp
      simp [hJ]
  refine ⟨hA,?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hL] with t ht htpos
  have hAd : HasDerivAt A (g t) t := by
    rw [show A = (fun t => ∫ s in (0:ℝ)..t,g s) from funext hA]
    exact ht 0
  have H := (((hasDerivAt_id t).const_mul (-q)).sub (hAd.const_mul p)).exp
  change HasDerivAt B _ t
  apply H.congr_deriv
  by_cases hu : U t.toNNReal ω < 0 <;> simp [B,g,S,hu,htpos] <;> ring
