-- Prove2me | solution 1 for GlobalTheory.ConjGal.wdAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:02.77703+00:00
-- url     : https://prove2.me/submissions/14186a1e-de9c-46ef-8ec6-cd1ce635e3d5

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbar
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbedding
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbedding
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WdConjAbove
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_ConjGal_wdPst_equiv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_3b.hex_35.Thm_GlobalTheory_ConjLocal_exists_conj_model
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_73.hex_ca.Thm_GlobalTheory_Pst_BridgeParam_wdPst_enlarge
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjGal
open Formalism.BasicNotions.Loc GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (B : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces B)
namespace GlobalTheory.ConjGal
theorem _root_.solution {a : ℕ} (r r' : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (M : GL (Fin a) (Om l))
    (hc : ∀ g, r' g = M * r g * M⁻¹) (hr : IsPstAt P B r) (hr' : IsPstAt P B r') :
    wdAt P ι B h hj r' = wdAt P ι B h hj r := by
  obtain ⟨L₁, r₁, hm₁, hV₁, e₁⟩ := wdAt_of_isPstAt ι B h hj hr
  obtain ⟨L₃, r₃, hm₃, hV₃, e₃⟩ := wdAt_of_isPstAt ι B h hj hr'
  have hA : L₁.1 ≤ (supExt L₁ L₃).1 := le_sup_left
  have hB : L₃.1 ≤ (supExt L₁ L₃).1 := le_sup_right
  have hm₁' : IsModel B r (supExt L₁ L₃) (mapRep (IntermediateField.inclusion hA).toRingHom r₁) :=
    ⟨hm₁.1.trans hA, by rw [← hm₁.2]; ext g i j; rfl⟩
  obtain ⟨L₂, hL, r₂, hm₂, e, he⟩ := GlobalTheory.ConjLocal.exists_conj_model M hc hm₁'
  have hC : L₃.1 ≤ L₂.1 := hB.trans hL
  have hr₃ : mapRep (IntermediateField.inclusion hC).toRingHom r₃ = r₂ :=
    IsModel.unique B r' ⟨hm₃.1.trans hC, by rw [← hm₃.2]; ext g i j; rfl⟩ hm₂
  have p₁ := GlobalTheory.PstExt.isPst_enlarge P B hA r₁ hV₁
  have p₁' := GlobalTheory.PstExt.isPst_enlarge P B hL _ p₁
  have p₃ := GlobalTheory.PstExt.isPst_enlarge P B hC r₃ hV₃
  rw [e₁, e₃, BridgeParam.wdPst_enlarge P ι B h hj hC r₃ hV₃, hr₃,
    BridgeParam.wdPst_enlarge P ι B h hj hA r₁ hV₁, BridgeParam.wdPst_enlarge P ι B h hj hL _ p₁]
  rw [hr₃] at p₃
  exact (wdPst_equiv P ι B h hj e he p₁' p₃).symm
end GlobalTheory.ConjGal
