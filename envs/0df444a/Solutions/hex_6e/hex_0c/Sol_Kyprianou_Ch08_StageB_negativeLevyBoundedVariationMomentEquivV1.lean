-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.negativeLevyBoundedVariationMomentEquivV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:18.558465+00:00
-- url     : https://prove2.me/submissions/b4b1a582-f48a-4ca9-a081-98823b450049

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) :
    (∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂ν) < ⊤ ↔
      Integrable (fun z : ℝ => min (1 : ℝ) |z|) ν := by
  let f := fun z : ℝ => min (1 : ℝ) |z|
  have hf : Measurable f := measurable_const.min measurable_id.abs
  have hnon : ∀ z, 0 ≤ f z := fun z => le_min zero_le_one (abs_nonneg z)
  have hSmallEq : Set.EqOn f (fun z : ℝ => |z|) (Ioo (-1) 0) := by
    intro z hz
    rw [show f z = min (1 : ℝ) |z| from rfl, min_eq_right]
    rw [abs_of_neg hz.2]
    linarith [hz.1]
  have hSmall :
      (∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂ν) < ⊤ ↔
        IntegrableOn f (Ioo (-1 : ℝ) 0) ν := by
    have hEq : (∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal (f z) ∂ν) =
        ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [hSmallEq hz]
    constructor
    · intro h
      exact ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnon)).mpr (hEq.symm ▸ h)⟩
    · intro h
      rw [← hEq]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnon)).mp h.hasFiniteIntegral
  refine ⟨?_,fun h => hSmall.mpr h.integrableOn⟩
  intro h
  have hLargeMeas : ν (Iic (-1 : ℝ)) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ?_) (hν.measure_setOf_abs_ge_lt_top zero_lt_one)
    intro z hz
    change z ≤ -1 at hz
    change (1 : ℝ) ≤ |z|
    rw [abs_of_neg (by linarith)]
    linarith
  have hLarge : IntegrableOn f (Iic (-1 : ℝ)) ν := by
    apply (integrableOn_const (C := (1 : ℝ)) hLargeMeas.ne).congr_fun _ measurableSet_Iic
    intro z hz
    have hz' : z ≤ -1 := hz
    dsimp only [f]
    rw [abs_of_neg (by linarith), min_eq_left (by linarith)]
  have hAE : ∀ᵐ z ∂ν, z ∈ Iio (0 : ℝ) := by
    rw [ae_iff]
    change ν {z : ℝ | ¬ z < 0} = 0
    simpa only [not_lt] using (show ν {z : ℝ | 0 ≤ z} = 0 from hneg)
  have he : Ioo (-1 : ℝ) 0 ∪ Iic (-1) = Iio 0 := by
    ext z
    simp only [mem_union,mem_Ioo,mem_Iic,mem_Iio]
    constructor
    · rintro (h|h)
      · exact h.2
      · linarith
    · intro h
      by_cases ht : -1 < z
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (le_of_not_gt ht)
  have hu := (hSmall.mp h).union hLarge
  rwa [he, IntegrableOn, Measure.restrict_eq_self_of_ae_mem hAE] at hu
