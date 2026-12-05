-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.reflected_negative_jump_moment_data
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:44:11.795367+00:00
-- url     : https://prove2.me/submissions/e5439c02-957c-46ec-931a-00f70bfcab07

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem solution (PiM : Measure ℝ) (hL : IsLevyMeasure PiM)
    (hlog : GOUHasLogJumpIntegrability PiM) :
    let Js := (PiM.restrict (Ioo (-1 : ℝ) 0)).map (fun b : ℝ => -b)
    let Jl := (PiM.restrict (Iic (-1 : ℝ))).map (fun b : ℝ => -b)
    SigmaFinite Js ∧ IsFiniteMeasure Jl ∧
    (∀ᵐ b ∂Js, 0 ≤ b) ∧ Integrable (fun b : ℝ => b^2) Js ∧
    (∀ᵐ b ∂Jl, 1 ≤ b) ∧ Integrable Real.log Jl := by
  let S := Ioo (-1 : ℝ) 0
  let L := Iic (-1 : ℝ)
  let f := fun b : ℝ => -b
  let Js := (PiM.restrict S).map f
  let Jl := (PiM.restrict L).map f
  have hf : Measurable f := measurable_id.neg
  have hs : ∀ᵐ z ∂PiM.restrict S, z ∈ S := ae_restrict_mem measurableSet_Ioo
  have hl : ∀ᵐ z ∂PiM.restrict L, z ∈ L := ae_restrict_mem measurableSet_Iic
  have hsn : ∀ᵐ b ∂Js, 0 ≤ b :=
    (ae_map_iff hf.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (hs.mono fun z hz => neg_nonneg.mpr hz.2.le)
  have hln : ∀ᵐ b ∂Jl, 1 ≤ b :=
    (ae_map_iff hf.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (hl.mono fun z hz => by change z ≤ -1 at hz; change 1 ≤ -z; linarith)
  haveI : SigmaFinite PiM := hL.sigmaFinite
  have hEmb : MeasurableEmbedding f := (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
  have hsFin : SigmaFinite Js := hEmb.sigmaFinite_map
  have hlFin : IsFiniteMeasure Jl := by
    refine ⟨?_⟩
    change ((PiM.restrict L).map f) univ < ⊤
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    refine (measure_mono (show L ⊆ {z : ℝ | 1 ≤ |z|} from ?_)).trans_lt
      (hL.measure_setOf_abs_ge_lt_top (ε := 1) zero_lt_one)
    intro z hz
    change z ≤ -1 at hz
    change 1 ≤ |z|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hsSq : Integrable (fun b : ℝ => b^2) Js := by
    have hme : Measurable (fun b : ℝ => b^2) := by fun_prop
    apply (lintegral_ofReal_ne_top_iff_integrable hme.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
    change (∫⁻ b, ENNReal.ofReal (b^2) ∂(PiM.restrict S).map f) ≠ ⊤
    rw [lintegral_map hme.ennreal_ofReal hf]
    have he : (∫⁻ z in S, ENNReal.ofReal ((-z)^2) ∂PiM) =
        ∫⁻ z in S, ENNReal.ofReal (min 1 (z^2)) ∂PiM := by
      apply lintegral_congr_ae
      filter_upwards [hs] with z hz
      have hsq : z^2 ≤ 1 := by
        have hz₁ : -1 < z := hz.1
        have hz₂ : z < 0 := hz.2
        nlinarith [mul_nonneg (show 0 ≤ z+1 by linarith) (show 0 ≤ -z by linarith)]
      simp only [neg_sq,min_eq_right hsq]
    change (∫⁻ z in S, ENNReal.ofReal ((-z)^2) ∂PiM) ≠ ⊤
    rw [he]
    exact ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL.2).ne
  have hLogL : Integrable Real.log Jl := by
    apply (lintegral_ofReal_ne_top_iff_integrable Real.measurable_log.aestronglyMeasurable
      (hln.mono fun b hb => Real.log_nonneg hb)).mp
    change (∫⁻ b, ENNReal.ofReal (Real.log b) ∂(PiM.restrict L).map f) ≠ ⊤
    rw [lintegral_map Real.measurable_log.ennreal_ofReal hf]
    have he : (∫⁻ z in L, ENNReal.ofReal (Real.log (-z)) ∂PiM) =
        ∫⁻ z in Iio (-1 : ℝ), ENNReal.ofReal (Real.log |z|) ∂PiM := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Iio]
      congr 1
      funext z
      by_cases hz : z < -1
      · rw [indicator_of_mem (show z ∈ L from hz.le), indicator_of_mem (show z ∈ Iio (-1 : ℝ) from hz),
          abs_of_neg (by linarith)]
      · rw [indicator_of_notMem (show z ∉ Iio (-1 : ℝ) from hz)]
        by_cases hz' : z ∈ L
        · rw [indicator_of_mem hz']
          have hz'' : z = -1 := le_antisymm hz' (not_lt.mp hz)
          simp [hz'']
        · rw [indicator_of_notMem hz']
    change (∫⁻ z in L, ENNReal.ofReal (Real.log (-z)) ∂PiM) ≠ ⊤
    rw [he]
    exact (show (∫⁻ z in Iio (-1 : ℝ), ENNReal.ofReal (Real.log |z|) ∂PiM) < ⊤ from hlog).ne
  exact ⟨hsFin,hlFin,hsn,hsSq,hln,hLogL⟩
