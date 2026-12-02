-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat.integral_form_sq_le_mul_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:49.109803+00:00
-- url     : https://prove2.me/submissions/daa2c422-0a11-4f9d-acdb-1d683b714b71

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
open GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
theorem _root_.solution (x y : Λ) : ((R.form x y : ℤ) : ℝ) ^ 2 ≤ R.normSq x * R.normSq y := by
  letI := R.hermitianSemiInnerProductCore
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) (R.P y) (R.P x)
  have h1 : ‖R.ip (R.P x) (R.P y)‖ = ‖R.ip (R.P y) (R.P x)‖ := by
    rw [← R.conj_hermitianForm_symm (R.P x) (R.P y), RCLike.norm_conj]
  have him : (R.ip (R.P y) (R.P x)).im = R.form x y := R.im x y
  have h2 : |((R.form x y : ℤ) : ℝ)| ≤ ‖R.ip (R.P y) (R.P x)‖ := by
    rw [← him]; exact Complex.abs_im_le_norm _
  have h3 : ‖R.ip (R.P y) (R.P x)‖ * ‖R.ip (R.P x) (R.P y)‖ ≤ R.normSq y * R.normSq x := h
  rw [h1] at h3
  calc ((R.form x y : ℤ) : ℝ) ^ 2 = |((R.form x y : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
    _ ≤ ‖R.ip (R.P y) (R.P x)‖ ^ 2 := by gcongr
    _ ≤ R.normSq x * R.normSq y := by nlinarith
end GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
