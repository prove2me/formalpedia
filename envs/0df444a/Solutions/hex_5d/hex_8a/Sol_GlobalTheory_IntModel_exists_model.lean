-- Prove2me | solution 1 for GlobalTheory.IntModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:52:46.357246+00:00
-- url     : https://prove2.me/submissions/958fe9ff-23dc-4e4e-8231-580321720586

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDiv
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Theorems.hex_44.hex_94.Thm_GlobalTheory_IntModel_topologicalKrullDim_eq_succ
import Theorems.hex_c6.hex_02.Thm_GlobalTheory_IntModel_exists_presents
import Theorems.hex_7c.hex_c2.Thm_GlobalTheory_IntModel_exists_model_pair
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AmpleDominates_eventually_isGenerated
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_9a.hex_60.Thm_GlobalTheory_isGenerated_O1
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CechPic
open scoped TensorProduct
open GlobalTheory GlobalTheory.IntModel
namespace GlobalTheory.IntModel
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ : Y.Dv), ∃ (M : TrueGeo.Model Y)
    (L : HermLB M.p) (r : (L.B.pull M.j).ι → Y.Fnˣ), Presents Δ (L.B.pull M.j) r := by
  intro F _ _ Y Δ
  obtain ⟨t, ht⟩ := (AmpleDominates.eventually_isGenerated Y.str Y.isAmple_projective_O_one (isLB_toLB Δ)).exists
  have hA : IsGenerated (lbPow Y.O1 t) := ((isGenerated_O1 F Y.N).pull Y.ι).pow t
  obtain ⟨X, π, j, hX, hπ, hfl, H, La, Lb, ea, eb⟩ := exists_model_pair (O := 𝓞 F) Y.str Y.isProjOver hA ht
  have := CommonModel.isProper_of_isProjOver hπ
  have hZ : Flat (spMap (Int.castRingHom (𝓞 F))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := 𝓞 F)).2 inferInstance
  have har : IsArithVar π Y.dim := ⟨inferInstance, inferInstance, hX, hπ, inferInstance,
    topologicalKrullDim_eq_succ (RingOfIntegers.not_isField F) H Y.topologicalKrullDim_eq⟩
  refine ⟨⟨X, π, har, j, H⟩, La.tens Lb.dual, exists_presents Δ (LB.isLB_pull (La.tens Lb.dual).isLB j) ?_⟩
  have e : cls _ (La.tens Lb.dual).isLB = cls _ La.isLB - cls _ Lb.isLB :=
    (cls_tens La.isLB Lb.dual.isLB _).trans ((congrArg _ (cls_dual Lb.isLB _)).trans (sub_eq_add_neg _ _).symm)
  refine Eq.trans ?_ (cls_pull (La.tens Lb.dual).isLB j _).symm
  rw [e, map_sub, ea, eb, cls_div hA.isLB (isLB_toLB Δ), sub_sub_cancel, toPic_apply]
end GlobalTheory.IntModel
