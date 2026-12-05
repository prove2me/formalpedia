-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gaussian_creeping_origin_formula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:31:12.531884+00:00
-- url     : https://prove2.me/submissions/d8827ae1-d8a4-439e-8216-1240f4200a33

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_ef.hex_92.Thm_Kyprianou_Ch08_StageB_source_exercise8_5_v3
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch06

open Kyprianou.Ch08.StageB

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hσ : 0 < D.gaussianCoefficient ^ 2) :
    HasDerivWithinAt (W 0) (derivWithin (W 0) (Ici 0) 0) (Ici 0) 0 ∧
    (P {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0}).toReal =
      D.gaussianCoefficient ^ 2 / 2 *
        (derivWithin (W 0) (Ici 0) 0 - Phi ψ 0 * W 0 0) := by
  have hregular_mass :
      (P {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0}).toReal = 1 := by
    obtain ⟨Y, hp, hY, hT⟩ := source_spectrally_negative_real_levy_version P D ψ hψ
    have hσ' : 0 < D.triplet.gaussianVariance := by
      exact_mod_cast (D.gaussianVarianceMatch ▸ hσ)
    have hnegY := Kyprianou.Ch07.realLevyProcessNegation P Y hY
    have hTneg := (realLevyTripletReflectedV1 P Y D.triplet.drift
      D.triplet.gaussianVariance D.triplet.levyMeasure hT).1
    have hregular := Kyprianou.Ch06.WorkerA.positiveRegularityGaussian
      P (fun t ω => -Y t ω) hnegY (-D.triplet.drift)
      D.triplet.gaussianVariance (D.triplet.levyMeasure.map fun z : ℝ => -z)
      hTneg hσ'
    have hset : {ω | tauMinus D.X 0 ω = 0} =ᵐ[P]
        {ω | Kyprianou.Ch06.firstEntranceTime (fun t ω => -Y t ω) 0 (Ioi 0) ω = 0} := by
      filter_upwards [hp] with ω hω
      have hclock : tauMinus D.X 0 ω =
          Kyprianou.Ch06.firstEntranceTime (fun t ω => -Y t ω) 0 (Ioi 0) ω := by
        unfold tauMinus Kyprianou.Ch06.firstEntranceTime
        apply congrArg sInf
        ext T
        simp only [mem_ofPred_eq, mem_image, zero_add, mem_Ioi, neg_pos, hω]
        exact ⟨fun ⟨t, ht, he, hv⟩ => ⟨t, ⟨ht, hv⟩, he⟩,
          fun ⟨t, ⟨ht, hv⟩, he⟩ => ⟨t, ht, he, hv⟩⟩
      change (tauMinus D.X 0 ω = 0) =
        (Kyprianou.Ch06.firstEntranceTime (fun t ω => -Y t ω) 0 (Ioi 0) ω = 0)
      rw [hclock]
    have hmass : P {ω | tauMinus D.X 0 ω = 0} = 1 :=
      (measure_congr hset).trans hregular
    have hsub : {ω | tauMinus D.X 0 ω = 0} ⊆
        {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0} := by
      intro ω h
      change tauMinus D.X 0 ω = 0 at h
      change postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0
      rw [h]
      change some (D.X 0 ω) = some 0
      rw [D.levy.start_zero]
    have hfull : P {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0} = 1 := by
      apply le_antisymm
      · exact (measure_mono (subset_univ _)).trans_eq measure_univ
      · rw [← hmass]
        exact measure_mono hsub
    rw [hfull, ENNReal.toReal_one]
  have hnotBV : ¬ HasBoundedVariationTriplet
      D.gaussianCoefficient D.triplet.levyMeasure := by
    intro hBV
    simp [hBV.1] at hσ
  have hzero : W 0 0 = 0 :=
    ((source_result8_6_v3 Ω P D ψ W hψ hW 0 le_rfl).1).2 hnotBV
  have hslope :=
     ((source_exercise8_5_v3.2 Ω P D ψ W hψ hW 0 le_rfl).1 hnotBV).1 hσ
  have hr : Tendsto (fun h : ℝ => (W 0 h - W 0 0) / h)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (2 / D.gaussianCoefficient ^ 2)) := EReal.tendsto_coe.mp hslope
  have hs : Ici (0 : ℝ) \ {(0 : ℝ)} = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne), fun h => ⟨h.le, h.ne.symm⟩⟩
  have H : HasDerivWithinAt (W 0) (2 / D.gaussianCoefficient ^ 2) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hs]
    simpa only [slope_fun_def_field, sub_zero] using hr
  have hder := H.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
  rw [hder]
  refine ⟨H, ?_⟩
  rw [hregular_mass, hzero, mul_zero, sub_zero]
  have ha : D.gaussianCoefficient ≠ 0 := by
    intro he
    simp [he] at hσ
  field_simp [ne_of_gt hσ, ha]
