-- Prove2me | solution 1 for GlobalTheory.LevPin.nonempty_equiv_classSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:14.878753+00:00
-- url     : https://prove2.me/submissions/823ec49f-b949-4ff1-a6d2-793f43e5cf3d

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentLatticeMarkingAdelic
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DictIsUnifOfMarkingRuleDictionary
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_63.hex_80.Thm_GlobalTheory_CechPicMul_cl_eq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_95.hex_c3.Thm_GlobalTheory_RepUniq_LocCoord_same
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Member
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LevPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevPin
theorem _root_.solution {G G' n : Type} [Group G] [Group G'] (f : G →* G') (Q K' : Subgroup G') (Γ K R : Subgroup G)
    (hf : Function.Surjective f) (hQ : Γ.map f = Q) (hR : ∀ h, f h = 1 ↔ h ∈ R) (hK : ∀ x ∈ K, f x ∈ K')
    (hK' : ∀ x ∈ K', ∃ y ∈ K, f y = x) (d : G → n) (hd : Function.Surjective d)
    (inv : ∀ h h', (∃ δ ∈ Γ, ∃ u ∈ R, ∃ κ ∈ K, h' = δ * h * u * κ) → d h' = d h)
    (same : ∀ h h', d h = d h' → ∃ δ ∈ Γ, ∃ u ∈ R, ∃ κ ∈ K, h' = δ * h * u * κ) :
    Nonempty (n ≃ Formalism.UG.ClassSet Q K') := by
  let cl : G → Formalism.UG.ClassSet Q K' := fun h => DoubleCoset.mk Q K' (f h)
  have cl_eq : ∀ h h', cl h = cl h' ↔ ∃ x ∈ Q, ∃ k ∈ K', f h' = x * f h * k := fun h h' => DoubleCoset.eq _ _ _ _
  have cls_of : ∀ h h', (∃ δ ∈ Γ, ∃ u ∈ R, ∃ κ ∈ K, h' = δ * h * u * κ) → cl h = cl h' := by
    rintro h _ ⟨δ, hδ, u, hu, κ, hκ, rfl⟩
    refine (cl_eq _ _).2 ⟨f δ, hQ ▸ Subgroup.mem_map_of_mem _ hδ, f κ, hK κ hκ, ?_⟩
    rw [map_mul, map_mul, map_mul, (hR u).2 hu, mul_one]
  have of_cls : ∀ h h', cl h = cl h' → ∃ δ ∈ Γ, ∃ u ∈ R, ∃ κ ∈ K, h' = δ * h * u * κ := by
    intro h h' e
    obtain ⟨x, hx, k, hk, e'⟩ := (cl_eq _ _).1 e
    rw [← hQ] at hx
    obtain ⟨δ, hδ, rfl⟩ := hx
    obtain ⟨κ, hκ, rfl⟩ := hK' _ hk
    refine ⟨δ, hδ, (δ * h)⁻¹ * h' * κ⁻¹, (hR _).1 ?_, κ, hκ, by group⟩
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, e']
    group
  choose rep hrep using hd
  refine ⟨Equiv.ofBijective (fun k => cl (rep k)) ⟨fun k k' e => ?_, fun x => ?_⟩⟩
  · have := inv _ _ (of_cls _ _ e)
    rwa [hrep, hrep, eq_comm] at this
  · obtain ⟨y, rfl⟩ : ∃ y, DoubleCoset.mk Q K' y = x := ⟨_, DoubleCoset.out_eq' _ _ x⟩
    obtain ⟨h, rfl⟩ := hf y
    exact ⟨d h, cls_of (rep (d h)) h (same _ _ (hrep _))⟩
end GlobalTheory.LevPin
