-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTSmooth.ct_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:07.434436+00:00
-- url     : https://prove2.me/submissions/f48e6948-d677-4a5b-a384-56bf80c4de45

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Theorems.hex_a3.hex_19.Thm_GlobalTheory_CompanionTheory_CTSmooth_integrable_fderiv
import Theorems.hex_3a.hex_8d.Thm_GlobalTheory_CompanionTheory_CTSmooth_hasFDerivAt_ct
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompanionTheory_CTSmooth_contDiffOn_ct
import Theorems.hex_be.hex_c0.Thm_GlobalTheory_CompanionTheory_CTSmooth_chart_ctFun
import Theorems.hex_f1.hex_92.Thm_GlobalTheory_CuspRep_JointCont_chart_mul_finGL_of_fix
import Theorems.hex_ba.hex_81.Thm_GlobalTheory_CuspRep_JointCont_continuous_finPart
import Theorems.hex_07.hex_31.Thm_GlobalTheory_CuspRep_JointCont_continuous_infPart
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_CuspRep_JointCont_unip_mul_eq
import Theorems.hex_8e.hex_0b.Thm_GlobalTheory_CuspRep_covol_lt_top
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Topology Filter Metric
open GlobalTheory.CuspRep.JointCont (finPart infPart unip_mul_eq continuous_infPart continuous_finPart chart_mul_finGL_of_fix)
open GlobalTheory.ThetaPull (invL invL_smooth)
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CompanionTheory.CTSmooth
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (φ : Sm E a), (∀ (γ : GL (Fin a) E) (g : GA E a), φ.1 (ratGL E a γ * g) = φ.1 g) → IsOpen {k | finRep E a k φ = φ} → ∀ [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → ∃ F : Sm E a, (∀ g, F.1 g = ∫ x in 𝓕, φ.1 (unip x * g) ∂μ) ∧ ∀ (X : Lie E a) (g : GA E a), (lie E a X F).1 g = ∫ x in 𝓕, (lie E a X φ).1 (unip x * g) ∂μ := by
  intro E _ _ _ a r φ hl ho _ _ μ 𝓕 hμ hF
  haveI := hμ
  have hfin := GlobalTheory.CuspRep.covol_lt_top μ 𝓕 hF
  haveI : IsFiniteMeasure (μ.restrict 𝓕) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hφ : LO φ := ⟨hl, ho⟩
  refine ⟨⟨fun g => ∫ x in 𝓕, φ.1 (unip x * g) ∂μ, fun g => ?_⟩, fun g => rfl, fun X g => ?_⟩
  · rw [chart_ctFun]
    exact contDiffOn_infty.2 fun n => contDiffOn_ct _ n φ hφ g
  · change fderiv ℝ (chart (fun g => ∫ x in 𝓕, φ.1 (unip x * g) ∂μ) g) (oneL E a) X = _
    have h1 : oneL E a ∈ invSet E a := isUnit_one
    rw [chart_ctFun, (hasFDerivAt_ct (μ.restrict 𝓕) hφ g h1).fderiv,
      ContinuousLinearMap.integral_apply (integrable_fderiv (μ.restrict 𝓕) hφ g h1)]
    rfl
end GlobalTheory.CompanionTheory.CTSmooth
