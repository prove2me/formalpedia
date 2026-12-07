-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:24:23.486554+00:00
-- url     : https://prove2.me/submissions/17da19d8-1e3d-42a4-8533-7024fe89a1b6

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC
namespace GlobalTheory.CompanionTheory.ParsC
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : M22), (Matrix.of κ).det ≠ 0 → ∀ φ : V2 → E,
    (∫ z, φ (mv κ z)) = ((‖(Matrix.of κ).det‖ ^ 2)⁻¹ : ℝ) • (∫ y, φ y) ∧ (Integrable φ → Integrable (fun z => φ (mv κ z))) := by
  intro E _ _ κ h φ
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of κ with hD
  set f : V2 →ₗ[ℝ] V2 := (Matrix.toLin' D).restrictScalars ℝ with hf
  have hdet : LinearMap.det f = Complex.normSq D.det := by
    rw [hf, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]
  have hpos : 0 < Complex.normSq D.det := Complex.normSq_pos.2 h
  have hne : LinearMap.det f ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure V2)) hne
  have hme : MeasurableEmbedding f :=
    ((LinearMap.equivOfDetNeZero f hne).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
  have hmv : ∀ z, mv κ z = f z := fun z => rfl
  have hn : Complex.normSq D.det = ‖D.det‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hfin : ENNReal.ofReal |(LinearMap.det f)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · have e1 : ∫ z, φ (mv κ z) = ∫ y, φ y ∂(Measure.map f volume) := by
      rw [hme.integral_map]; rfl
    rw [e1, hmap, integral_smul_measure, hdet, abs_inv, abs_of_pos hpos,
      ENNReal.toReal_ofReal (by positivity), hn]
  · intro hφ
    have e2 : Integrable φ (Measure.map f volume) := by
      rw [hmap]; exact hφ.smul_measure hfin
    exact (hme.integrable_map_iff.1 e2)
end GlobalTheory.CompanionTheory.ParsC
