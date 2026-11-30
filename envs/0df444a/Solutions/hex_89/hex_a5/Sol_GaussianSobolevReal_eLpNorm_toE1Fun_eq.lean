-- Prove2me | solution 1 for GaussianSobolevReal.eLpNorm_toE1Fun_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:10.063512+00:00
-- url     : https://prove2.me/submissions/324e644c-fb5d-4ce0-9f5f-1db5305e4d0f

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_bd.hex_03.Thm_GaussianSobolevReal_measurable_equivE1Real_symm
import Theorems.hex_2a.hex_fb.Thm_GaussianSobolevReal_measurable_equivE1Real
import Theorems.hex_bd.hex_37.Thm_GaussianSobolevReal_stdGaussianE_1_eq_map_gaussianReal

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    eLpNorm (toE1Fun f) p (stdGaussianE 1) = eLpNorm f p (gaussianReal 0 1) := by
  unfold toE1Fun
  rw [stdGaussianE_1_eq_map_gaussianReal]
  -- The key: f ∘ equivE1Real is AEStronglyMeasurable on map measure
  have hg : AEStronglyMeasurable (f ∘ equivE1Real) (Measure.map equivE1Real.symm (gaussianReal 0 1)) := by
    -- Use comp_measurable: AEStronglyMeasurable g (map f μ) → Measurable f → AEStronglyMeasurable (g ∘ f) μ
    -- Here μ = map e.symm (gaussianReal 0 1), f = e, g = f (the original function)
    -- So map e μ = map e (map e.symm (gaussianReal 0 1)) = gaussianReal 0 1
    have h_map_map : Measure.map equivE1Real (Measure.map equivE1Real.symm (gaussianReal 0 1)) = gaussianReal 0 1 := by
      rw [Measure.map_map measurable_equivE1Real measurable_equivE1Real_symm]
      simp only [Equiv.self_comp_symm]
      exact Measure.map_id
    rw [← h_map_map] at hf
    exact hf.comp_measurable measurable_equivE1Real
  -- Use eLpNorm_map_measure: eLpNorm g (map f μ) = eLpNorm (g ∘ f) μ
  rw [eLpNorm_map_measure hg measurable_equivE1Real_symm.aemeasurable]
  -- (f ∘ e) ∘ e.symm = f by congruence
  congr 1
end GaussianSobolevReal
