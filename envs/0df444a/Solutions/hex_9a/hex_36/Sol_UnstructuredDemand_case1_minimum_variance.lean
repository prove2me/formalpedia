-- Prove2me | solution 1 for UnstructuredDemand.case1_minimum_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:08:43.052774+00:00
-- url     : https://prove2.me/submissions/2aebeee1-17cc-46a4-a68a-7541ab8a8889

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Theorems.hex_9e.hex_4a.Thm_UnstructuredDemand_case1BiasCorrected_in_class
import Theorems.hex_ec.hex_5d.Thm_UnstructuredDemand_case1_variance_lower_bound

open MeasureTheory UnstructuredDemand

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    InCase1EstimatorClass E μ (case1BiasCorrected E) ∧
      ∀ (est : ℕ → Ω → ℝ) (c : Ω → Vec dz) (d : Ω → Fin τ → Vec dm),
        Case1OrthogonalWeights E μ c d → HasCase1LinearExpansion E μ est c d →
          ∀ᵐ w ∂μ, case1Variance E μ w ≤ case1ClassVariance E μ c d w :=
  ⟨case1BiasCorrected_in_class dγ dz dm dMarket τ E μ hA1 hγ,
    fun _ c d hcd _ => case1_variance_lower_bound dγ dz dm dMarket τ E μ hA1 c d hcd⟩
