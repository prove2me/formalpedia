-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gaussian_lower_origin_contact_mass_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:19:24.397961+00:00
-- url     : https://prove2.me/submissions/225fe5c8-601a-48ab-9d0b-cf35b70ca58e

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

/-- The Gaussian mass at level zero is one by lower regularity. This
only uses the measure-one form of regularity, not measurability of the
original, uncompleted event. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hσ : 0 < D.gaussianCoefficient ^ 2) :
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

