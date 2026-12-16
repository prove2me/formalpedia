-- Prove2me | solution 1 for GlobalTheory.NonFieldType.productClause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:27.455815+00:00
-- url     : https://prove2.me/submissions/56609a41-08f7-48fa-82b1-c3b8b7f59c85

import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_cb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfAdjointFactorIdempotentOrthogonalSplittingRaStatement
import Definitions.hex_aa.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanishStatement
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTorusFundamentalDomainFiniteMeasureStatement
import Definitions.hex_d5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegralStatement
import Definitions.hex_23.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcreteStatement
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishing
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_NonFieldType_isMulCommutative_cent_ratEmb
import Theorems.hex_ea.hex_8b.Thm_GlobalTheory_NonFieldType_ratEmb_mem_GQ
import Theorems.hex_a3.hex_ed.Thm_GlobalTheory_NonFieldType_covol_lt_top
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_10.hex_18.Thm_GlobalTheory_AnisoCovol_covol_lt_top
import Theorems.hex_59.hex_15.Thm_GlobalTheory_ArchVanish_isMulCommutative_cent_ratEmb
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_43.hex_7d.Thm_GlobalTheory_Orb_IsTestFin_isFinFamily
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_Orb_continuous_archCoord
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_ee.hex_78.Thm_GlobalTheory_Orb_continuous_of_mem_ccSmooth
import Theorems.hex_db.hex_60.Thm_GlobalTheory_Orb_hasOrbInt_tensor
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_99.hex_4a.Thm_GlobalTheory_Orb_isMulCommutative_cent_HA
import Theorems.hex_91.hex_e3.Thm_GlobalTheory_Orb_isMulRightInvariant_cent
import Theorems.hex_c2.hex_4b.Thm_GlobalTheory_Orb_isProperOrbit_GArch
import Theorems.hex_f6.hex_56.Thm_GlobalTheory_Orb_isProperOrbit_GLoc
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_Orb_isRegSS_projArch_ratEmb
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_Orb_isRegSS_proj_ratEmb
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_Orb_regular_semisimple_adelic
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_Orb_tensor_mem_ccAd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_21.hex_90.Thm_GlobalTheory_T_classTerm_eq_volume_mul_orbitalIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms (plusAlg genAlg)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH NoFixed radical)
open GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.NonFieldType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
set_option maxHeartbeats 4000000
namespace GlobalTheory.NonFieldType
theorem _root_.solution {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : TypeDataG V} {U : AuxiliaryPlaceHermitianSpace V}
    {μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)} {μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)}
    {μ : Measure (GA D V)} (hμ : IsRestrictedProd D.sp.cm.sig V.gram (frameLat V) μa μf μ)
    {fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ} {ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ}
    (ha : IsTestArchG M μa fa) (hf : IsTestFin T U μf ff)
    {γ : GRat D.sp.cm.sig V.gram} (hγ : IsNonFieldAniso D.sp.cm.sig V.gram γ.1.1) :
    ProductClause μa μf μ fa ff (ratEmb D.sp.cm.sig V.gram γ) := by
  intro dta dtf dt hdt 𝓣 h𝓣
  have hreg := hγ.1
  have hcm := isCMExt_host D
  have hJ := isHermND_gram V
  obtain ⟨hta, htf, htt, -⟩ := id hdt
  have i1 : ∀ w, (dta w).IsMulRightInvariant := fun w =>
    haveI := hta w; isMulRightInvariant_cent (isMulCommutative_cent_HA (isRegSS_projArch_ratEmb hreg w)) _
  have i2 : ∀ v, (dtf v).IsMulRightInvariant := fun v =>
    haveI := htf v; isMulRightInvariant_cent (isMulCommutative_cent_HA (isRegSS_proj_ratEmb hreg v)) _
  have hvol : dt 𝓣 < ⊤ := @covol_lt_top D V γ hγ dt htt 𝓣 h𝓣
  have hfa : ∀ w, Continuous (fa w) ∧ HasCompactSupport (fa w) := fun w =>
    ⟨continuous_of_mem_ccSmooth (continuous_archCoord _ _ w) (ha.mem w), (ha.mem w).1⟩
  have hff : IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff := hf.isFinFamily
  have hKv := (regular_semisimple_adelic hcm hJ (frameLat V) γ hreg).1
  have hpa : ∀ w, IsProperOrbit (cent (projArch D.sp.cm.sig V.gram w (ratEmb D.sp.cm.sig V.gram γ)))
      (projArch D.sp.cm.sig V.gram w (ratEmb D.sp.cm.sig V.gram γ)) := fun w =>
    isProperOrbit_GArch hcm hJ (isRegSS_projArch_ratEmb hreg w)
  have hpf : ∀ v, IsProperOrbit (cent (proj D.sp.cm.sig V.gram v (ratEmb D.sp.cm.sig V.gram γ)))
      (proj D.sp.cm.sig V.gram v (ratEmb D.sp.cm.sig V.gram γ)) := fun v =>
    isProperOrbit_GLoc hcm hJ (isRegSS_proj_ratEmb hreg v)
  obtain ⟨-, hoa, hob, h1, hO⟩ := @hasOrbInt_tensor _ _ _ _ _ _ _ _ _ _ (frameLat V) _ μa μf μ _ dta dtf dt fa ff
    hμ hdt i1 i2 hfa hff hKv (fun w => Or.inl (hpa w)) (fun v => Or.inl (hpf v))
  refine ⟨hvol, _, _, hoa, hob, h1, hO, fun 𝓕 h𝓕 => ?_⟩
  have hc := continuous_of_mem_ccAd (tensor_mem_ccAd ha.mem hf.isFinFamily)
  exact @GlobalTheory.T.classTerm_eq_volume_mul_orbitalIntegral (GA D V) _ _ _ _ _ _ _ _ (GQ V) _ (ratEmb D.sp.cm.sig V.gram γ) (ratEmb_mem_GQ γ)
    (isMulCommutative_cent_ratEmb hreg) μ hμ.2.2.1 dt htt 𝓣 h𝓣 hvol _ _ hc.1 hc.2 hO 𝓕 h𝓕
end GlobalTheory.NonFieldType
