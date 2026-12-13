-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvRefractionExistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:40.859919+00:00
-- url     : https://prove2.me/submissions/295a551f-325b-426d-b1dc-142b78fb61ae

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f7.hex_9e.Thm_RefractedLevy2010_Bridges_bvDriverDerivative
import Theorems.hex_f7.hex_b7.Thm_RefractedLevy2010_Bridges_derivativeDrivenExistence
import Theorems.hex_37.hex_4c.Thm_RefractedLevy2010_Bridges_pathwiseUniqueness

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hBV : X.BoundedVariation) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω := by
  obtain ⟨U,hU⟩ := RefractedLevy2010.Bridges.derivativeDrivenExistence X hcomplete δ b x
    X.drift hδ.1.le (hδ.2 hBV) (RefractedLevy2010.Bridges.bvDriverDerivative X hBV)
  exact ⟨U,hU,fun V hV =>
    RefractedLevy2010.Bridges.pathwiseUniqueness X δ hδ.1.le b x U V hU hV⟩
