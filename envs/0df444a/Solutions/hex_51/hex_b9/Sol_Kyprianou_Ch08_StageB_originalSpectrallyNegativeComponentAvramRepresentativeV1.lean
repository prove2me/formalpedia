-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.originalSpectrallyNegativeComponentAvramRepresentativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:19.93051+00:00
-- url     : https://prove2.me/submissions/33f94782-22a8-4d69-a9d8-8083f6114537

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d8.hex_de.Thm_Kyprianou_Ch08_StageB_spectrallyNegativeComponentAddPositiveDriftModelV1
import Theorems.hex_40.hex_ad.Thm_Kyprianou_Ch08_StageB_avramRecordAddDeterministicLinearDriftV1
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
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
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNeg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)) :
    ∃ (F : Filtration ℝ≥0 mΩ) (B : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ w ∂P, ∀ t, B.X t w = X t w) ∧ B.ν = T.levyMeasure ∧ B.c = T.drift ∧
        B.σ^2 = (T.gaussianVariance : ℝ) := by
  obtain ⟨c,D,_,hDX,hDT⟩ := spectrallyNegativeComponentAddPositiveDriftModelV1 P X T hX hNeg hChar
  let ψ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  have hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ := by
    intro b t hb ht
    obtain ⟨hI,hE⟩ := source_result81_law_positive_mgf Ω P D t b hb
    refine ⟨hI,?_⟩
    change ψ b = Real.log (∫ w, Real.exp (b*D.X t w) ∂P)/(t : ℝ)
    rw [hE, Real.log_exp]
    change ψ b = (t : ℝ)*ψ b/(t : ℝ)
    rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast ht.ne')]
  obtain ⟨F,A,hA,hAc,hAσ,hAν,_⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  obtain ⟨B,hB,hBc,hBν,hBσ⟩ := avramRecordAddDeterministicLinearDriftV1 A (-c)
  refine ⟨F,B,?_,?_,?_,?_⟩
  · filter_upwards [hA] with w hw
    intro t
    rw [hB]
    change A.X t w + -c*(t : ℝ) = X t w
    rw [hw t,hDX]
    change X t w+c*(t : ℝ)+-c*(t : ℝ) = X t w
    ring
  · rw [hBν,hAν,hDT]
  · rw [hBc,hAc,hDT]
    change T.drift+c+-c = T.drift
    ring
  · rw [hBσ,hAσ,D.gaussianVarianceMatch,hDT]
