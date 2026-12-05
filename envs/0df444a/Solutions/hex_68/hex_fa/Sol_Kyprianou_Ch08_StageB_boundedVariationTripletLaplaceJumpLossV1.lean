-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedVariationTripletLaplaceJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:36.1655+00:00
-- url     : https://prove2.me/submissions/f03db527-f0c1-4605-9c1b-477d9e2e51fc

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
    (a : ℝ) (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) (hBV : HasBoundedVariationTriplet 0 ν)
    (b : ℝ) (hb : 0 < b) :
    let G := fun z : ℝ => (1 - Real.exp (b*z))/b
    Integrable G ν ∧ 0 ≤ᵐ[ν] G ∧
      tripletLaplace a 0 ν b / b = bvDrift a ν - (∫ z, G z ∂ν) := by
  intro G
  let K := (Ioo (-1 : ℝ) 0).indicator (fun z : ℝ => z)
  have hgm : Measurable G := by dsimp [G]; fun_prop
  have hnegAE : ∀ᵐ z ∂ν, z ∈ Iio (0 : ℝ) := by
    rw [ae_iff]
    change ν {z : ℝ | ¬ z < 0} = 0
    simpa only [not_lt] using (show ν {z : ℝ | 0 ≤ z} = 0 from hneg)
  have hGn (z : ℝ) (hz : z < 0) : 0 ≤ G z :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hz.le))) hb.le
  have hbG (z : ℝ) : G z ≤ -z := by
    change (1 - Real.exp (b*z))/b ≤ -z
    apply (div_le_iff₀ hb).mpr
    linarith [Real.add_one_le_exp (b*z)]
  have hSmall : IntegrableOn G (Ioo (-1 : ℝ) 0) ν := by
    have hn : 0 ≤ᵐ[ν.restrict (Ioo (-1 : ℝ) 0)] G :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun z hz => hGn z hz.2)
    refine ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hBV.2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact ENNReal.ofReal_le_ofReal ((hbG z).trans_eq (abs_of_neg hz.2).symm)
  have hLargeMeasure : ν (Iic (-1 : ℝ)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (hν.measure_setOf_abs_ge_lt_top zero_lt_one)
    intro z hz
    change z ≤ -1 at hz
    change (1 : ℝ) ≤ |z|
    rw [abs_of_neg (by linarith)]
    linarith
  have hLarge : IntegrableOn G (Iic (-1 : ℝ)) ν := by
    have hn : 0 ≤ᵐ[ν.restrict (Iic (-1 : ℝ))] G :=
      (ae_restrict_mem measurableSet_Iic).mono (fun z hz => hGn z (by have : z ≤ -1 := hz; linarith))
    refine ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    calc
      _ ≤ ∫⁻ _ in Iic (-1 : ℝ), ENNReal.ofReal (1/b) ∂ν :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (b*z)]) hb.le)
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLargeMeasure
  have hU : Ioo (-1 : ℝ) 0 ∪ Iic (-1) = Iio 0 := by
    ext z
    simp only [mem_union, mem_Ioo, mem_Iic, mem_Iio]
    constructor
    · rintro (h | h)
      · exact h.2
      · linarith
    · intro h
      by_cases hh : z ≤ -1
      · exact Or.inr hh
      · exact Or.inl ⟨lt_of_not_ge hh,h⟩
  have hGi : Integrable G ν := by
    have h := hSmall.union hLarge
    rwa [hU, IntegrableOn, Measure.restrict_eq_self_of_ae_mem hnegAE] at h
  have hK0 : IntegrableOn (fun z : ℝ => z) (Ioo (-1 : ℝ) 0) ν :=
    ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr
      (by simpa only [Real.norm_eq_abs] using hBV.2)⟩
  have hKi : Integrable K ν := hK0.integrable_indicator measurableSet_Ioo
  have he : (fun z : ℝ => Real.exp (b*z) - 1 - (if -1 < z then b*z else 0)) =ᵐ[ν]
      fun z => b * -(G z + K z) := by
    filter_upwards [hnegAE] with z hz
    change z < 0 at hz
    by_cases hs : -1 < z
    · rw [if_pos hs]
      dsimp [G,K]
      rw [indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 0 from ⟨hs,hz⟩)]
      field_simp [hb.ne']
      <;> ring
    · rw [if_neg hs]
      dsimp [G,K]
      rw [indicator_of_notMem (show z ∉ Ioo (-1 : ℝ) 0 from fun hm => hs hm.1)]
      field_simp [hb.ne']
      ring
  refine ⟨hGi,hnegAE.mono (fun z hz => hGn z hz),?_⟩
  have hIntK : (∫ z, K z ∂ν) = ∫ z in Ioo (-1 : ℝ) 0, z ∂ν :=
    integral_indicator measurableSet_Ioo
  unfold tripletLaplace bvDrift
  rw [integral_congr_ae he, integral_const_mul, integral_neg, integral_add hGi hKi, hIntK]
  field_simp [hb.ne']
  ring
