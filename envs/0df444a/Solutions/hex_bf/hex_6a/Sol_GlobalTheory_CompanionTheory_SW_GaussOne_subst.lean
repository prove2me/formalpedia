-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GaussOne.subst
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:44:29.235262+00:00
-- url     : https://prove2.me/submissions/a512cfd0-a0e9-496e-9673-e7df12f95ddf

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_7a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SimultaneousNormalFormMajorant
import Definitions.hex_87.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealGaussianFourierTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GaussOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.GaussOne
theorem _root_.solution (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (F : (ι → ℝ) → ℂ) (hF : Continuous F) :
    (Integrable (fun u => F (g *ᵥ u)) → Integrable F) ∧
      ∫ u, F (g *ᵥ u) = ((|g.det|⁻¹ : ℝ) : ℂ) * ∫ x, F x := by
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hg
  have hc : Continuous (Matrix.toLin' g) := LinearMap.continuous_of_finiteDimensional _
  have hc0 : ENNReal.ofReal |(g.det)⁻¹| ≠ 0 := by
    simpa [abs_pos] using hg
  constructor
  · intro h
    have h1 : Integrable F (Measure.map (Matrix.toLin' g) volume) :=
      (integrable_map_measure hF.aestronglyMeasurable hc.aemeasurable).2 h
    rw [hm] at h1
    exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 h1
  · have h1 : ∫ u, F (Matrix.toLin' g u) = ∫ x, F x ∂(Measure.map (Matrix.toLin' g) volume) :=
      (integral_map hc.aemeasurable hF.aestronglyMeasurable).symm
    have h2 : ∫ u, F (g *ᵥ u) = ∫ u, F (Matrix.toLin' g u) := rfl
    rw [h2, h1, hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
      Complex.real_smul]
end GlobalTheory.CompanionTheory.SW.GaussOne
