-- Prove2me | solution 1 for GlobalTheory.IntModel.exists_model_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:49:24.39484+00:00
-- url     : https://prove2.me/submissions/2adc862f-13a9-4c5e-a55c-3470cd525ed2

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDiv
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Theorems.hex_59.hex_84.Thm_GlobalTheory_IntModel_exists_flat_model_two
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_IntModel_pull_cls_O1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_68.Thm_GlobalTheory_IsGenerated_exists_fin_succ
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    {Y : Scheme.{0}} [IsIntegral Y] (q : Y ⟶ Sp K) (hq : IsProjOver q) {A B : LB Y} (hA : IsGenerated A)
    (hB : IsGenerated B) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp O) (j : Y ⟶ X), IsIntegral X ∧ IsProjOver π ∧ Flat π ∧
      IsPullback j q π (spMap (algebraMap O K)) ∧ ∃ La Lb : HermLB π,
        pull j (cls _ La.isLB) = cls _ hA.isLB ∧ pull j (cls _ Lb.isLB) = cls _ hB.isLB := by
  obtain ⟨a, sa, hsa⟩ := hA.exists_fin_succ
  obtain ⟨b, sb, hsb⟩ := hB.exists_fin_succ
  let c := q ≫ spMap (algebraMap O K)
  obtain ⟨X, π, j, hX, hπ, hfl, H, ⟨ga, ha₁, ha₂⟩, gb, hb₁, hb₂⟩ := exists_flat_model_two q hq
    ⟨a, 𝟙 _, inferInstance, Category.id_comp _⟩ ⟨b, 𝟙 _, inferInstance, Category.id_comp _⟩ (ProjSpace.toProj_str c sa hsa)
    (ProjSpace.toProj_str c sb hsb)
  have ea := pull_cls_O1 j c hA.isLB sa hsa ga ha₁ (LB.isLB_pull (ProjSpace.O1_isLB O a) ga)
  have eb := pull_cls_O1 j c hB.isLB sb hsb gb hb₁ (LB.isLB_pull (ProjSpace.O1_isLB O b) gb)
  obtain ⟨La, hLa⟩ : ∃ L : HermLB π, L.B = (ProjSpace.O1 O a).pull ga := ⟨(ProjSpace.hermitianTwistingSheaf O a).pull ga ha₂, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ L : HermLB π, L.B = (ProjSpace.O1 O b).pull gb := ⟨(ProjSpace.hermitianTwistingSheaf O b).pull gb hb₂, rfl⟩
  refine ⟨X, π, j, hX, hπ, hfl, H, La, Lb, ?_, ?_⟩
  · rw [← ea]
    congr 2
  · rw [← eb]
    congr 2
end GlobalTheory.IntModel
