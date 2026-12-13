-- Prove2me | solution 1 for RefractedLevy2010.Bridges.avramGaussianMarginal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:26:52.349966+00:00
-- url     : https://prove2.me/submissions/57c30666-557d-4441-97e7-9c89eaf1d7ee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_7e.hex_8b.Thm_RefractedLevy2010_Bridges_gaussianCharacteristicWitness
import Theorems.hex_97.hex_2e.Thm_RefractedLevy2010_Bridges_pureGaussianMarginalProduct

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθp : 0 < X.ψ θ) (hσ : 0 < X.σ) :
    ∃ v : ℝ≥0, 0 < v ∧ ∀ t : ℝ≥0, ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      P.map (X.X t) = (μ.prod (gaussianReal 0 (t*v))).map (fun p : ℝ×ℝ => p.1+p.2) := by
  obtain ⟨T,hv,hCh⟩ := RefractedLevy2010.Bridges.gaussianCharacteristicWitness X θ hθ hθp hσ
  letI := X.isProbability
  refine ⟨T.gaussianVariance,hv,fun t => ?_⟩
  obtain ⟨M,hM,hEq⟩ := RefractedLevy2010.Bridges.pureGaussianMarginalProduct T t
  letI := hM
  refine ⟨M,hM,?_⟩
  apply Measure.ext_of_charFun
  funext ξ
  rw [hCh,hEq]
