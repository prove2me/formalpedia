-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas.ballMeas_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:36.933098+00:00
-- url     : https://prove2.me/submissions/af417838-f031-4f4e-83a5-f474cc7c484e

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotentialStatement
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
import Definitions.hex_be.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_apply
import Theorems.hex_b1.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallInverse_isOpen_ballDom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped Pointwise NNReal
open Measure
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
theorem _root_.solution {A : (Fin n → ℂ) → Fin n → ℂ} (hA : DifferentiableOn ℂ A (ballDom q))
    (hAD : ∀ t ∈ ballDom q, A t ∈ ballDom q) (hinj : Set.InjOn A (ballDom q))
    (hd : ∀ t ∈ ballDom q, ballDens q t =
      ‖LinearMap.det ((fderiv ℂ A t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))‖ ^ 2 *
        ballDens q (A t))
    {S : Set (Fin n → ℂ)} (hS : MeasurableSet S) (hSD : S ⊆ ballDom q) :
    ballMeas q (A '' S) = ballMeas q S := by
  have hD : IsOpen (ballDom q) := BallInverse.isOpen_ballDom q
  have hder : ∀ t ∈ S, HasFDerivWithinAt A ((fderiv ℂ A t).restrictScalars ℝ) S t := fun t ht =>
    (((hA.differentiableAt (hD.mem_nhds (hSD ht))).hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  have hinjS : Set.InjOn A S := hinj.mono hSD
  have hmeas : MeasurableSet (A '' S) := measurable_image_of_fderivWithin hS hder hinjS
  have himg : A '' S ⊆ ballDom q := by
    rintro _ ⟨t, ht, rfl⟩
    exact hAD t (hSD ht)
  rw [ballMeas_apply q hmeas himg, ballMeas_apply q hS hSD,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hder hinjS]
  refine setLIntegral_congr_fun hS fun t ht => ?_
  have hdet : |((fderiv ℂ A t).restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)).det| =
      ‖LinearMap.det ((fderiv ℂ A t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))‖ ^ 2 := by
    have h1 : ((fderiv ℂ A t).restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)).det =
        Algebra.norm ℝ (LinearMap.det ((fderiv ℂ A t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
          (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) :=
      LinearMap.det_restrictScalars (f := ((fderiv ℂ A t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
          (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    rw [h1, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]
  show ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
  rw [hdet, ← ENNReal.ofReal_mul (by positivity), ← hd t (hSD ht)]
end GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
