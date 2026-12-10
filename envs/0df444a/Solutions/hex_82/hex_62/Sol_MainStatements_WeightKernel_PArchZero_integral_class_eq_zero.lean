-- Prove2me | solution 1 for MainStatements.WeightKernel.PArchZero.integral_class_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:49:04.713438+00:00
-- url     : https://prove2.me/submissions/a47b5fcf-ca00-46c1-b0cd-553a4458312a

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_0b.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchZero
import Theorems.hex_76.hex_1b.Thm_MainStatements_WeightKernel_PArchZero_integrableOn_class
import Theorems.hex_83.hex_d2.Thm_MainStatements_WeightKernel_PArchZero_abstract_zero
import Theorems.hex_ef.hex_da.Thm_MainStatements_WeightKernel_PArchZero_tensor_update
import Theorems.hex_79.hex_93.Thm_MainStatements_WeightKernel_PArchZero_rest_conj
import Theorems.hex_94.hex_39.Thm_MainStatements_WeightKernel_PArchZero_continuous_rest
import Theorems.hex_fd.hex_bb.Thm_MainStatements_WeightKernel_PArchZero_update_mem
import Theorems.hex_4e.hex_6c.Thm_Formalism_HermitianLattices_Ext_L3_BallB_update_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_AdelicU_continuous_projArch
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_33.hex_04.Thm_GlobalTheory_Orb_ccArch_eq
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_c2.hex_4b.Thm_GlobalTheory_Orb_isProperOrbit_GArch
import Theorems.hex_6c.hex_09.Thm_GlobalTheory_Orb_isRegSS_archMat_iff
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_Orb_isRegSS_projArch_ratEmb
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_Orb_tensor_mem_ccAd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_SplitTorusZero_rat_mem_GQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchZero
variable {D : D7} {V : HSp D}
set_option maxHeartbeats 2000000
namespace MainStatements.WeightKernel.PArchZero
theorem _root_.solution (hB : BumpOn) (hW : Weight) (hV : Vanish) (hFD : FDRight) (hG : ArchGroup)
    (hU : ArchUnimod) (hR : MainStatements.RegularCuspidalTrace.RegClassInt) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ)
    (hfa : ∀ w, fa w ∈ CcArch D.sp.cm.sig V.gram w) (hff : IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff)
    (hcusp : ∀ fa' : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ, (∀ w, fa' w ∈ CcArch D.sp.cm.sig V.gram w) →
      MainStatements.RegularCuspidalTrace.IsCuspFn (tensor D.sp.cm.sig V.gram fa' ff))
    (γ : GF V) (hγ : IsRegSS γ.1.1) (w : InfinitePlace D.host.F) (μw : Measure (GArch D.sp.cm.sig V.gram w))
    [μw.IsHaarMeasure] (ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ)))) [ds.IsHaarMeasure]
    [ds.IsMulRightInvariant] (horb : HasOrbInt μw (projArch D.sp.cm.sig V.gram w (rat V γ)) ds (fa w) 0)
    {𝓕 : Set (GA D V)} (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ) :
    ∫ x in 𝓕, GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel (GQ V) (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x ∂μ = 0 := by
  classical
  have hcm := isCMExt_host D
  obtain ⟨ρ, rfl⟩ := (placeOf_bijective D).2 w
  let τ := embOverOf D ρ
  have hcc := ccArch_eq (J := V.gram) hcm τ
  have hreg := isRegSS_projArch_ratEmb (σ := D.sp.cm.sig) (J := V.gram) hγ (placeOf D ρ)
  obtain ⟨B, hw⟩ := hW _ _ _ _ (hG D V _ τ) _ ((isRegSS_archMat_iff hcm τ).2 hreg)
    (isProperOrbit_GArch hcm (GlobalTheory.Orb.isHermND_gram V) hreg)
  haveI := hU D V _ μw inferInstance
  have hm : ∀ φ ∈ CcMat (archMat D.sp.cm.sig V.gram τ), ∀ u,
      Function.update fa (placeOf D ρ) φ u ∈ CcArch D.sp.cm.sig V.gram u :=
    fun φ hφ => update_mem hfa _ (hcc ▸ hφ)
  have e0 := tensor_update fa ff (placeOf D ρ) (fa (placeOf D ρ))
  rw [Function.update_eq_self] at e0
  rw [e0]
  exact abstract_zero hB hV hFD (G := GA D V) (GQ V) μ h𝓕 (GlobalTheory.SplitTorusZero.rat_mem_GQ γ)
    (archMat D.sp.cm.sig V.gram τ) (hG D V _ τ).2.1 (projArch D.sp.cm.sig V.gram (placeOf D ρ))
    (continuous_projArch _ _ _) (embArch D.sp.cm.sig V.gram (placeOf D ρ)) (projArch_embArch_self _ _ _)
    (rest fa ff (placeOf D ρ)) (continuous_rest hfa hff _) (rest_conj fa ff _)
    (fun φ hφ => tensor_update fa ff _ φ ▸ (continuous_of_mem_ccAd (tensor_mem_ccAd (hm φ hφ) hff)).2)
    (fun φ hφ => tensor_update fa ff _ φ ▸
      integrableOn_class hR μ (tensor_mem_ccAd (hm φ hφ) hff) (hcusp _ (hm φ hφ)) γ hγ h𝓕)
    B hw μw ds _ (hcc ▸ hfa _) horb
end MainStatements.WeightKernel.PArchZero
