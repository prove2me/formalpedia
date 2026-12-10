-- Prove2me | solution 1 for GlobalTheory.DualApprox.exists_stage_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:25.223057+00:00
-- url     : https://prove2.me/submissions/09b9037f-93bc-4da8-a210-7a3bbc085f1c

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffine
import Theorems.hex_43.hex_cf.Thm_GlobalTheory_DualApprox_whiskerLeft_toStage_left
import Theorems.hex_68.hex_f4.Thm_GlobalTheory_DualApprox_whiskerLeft_stageMap_left
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bb.hex_3a.Thm_GlobalTheory_exists_lbIso_of_isLimit
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualApprox
variable (R : Type) [CommRing R]
variable {R}
variable (R) (C : Type) [CommRing C] [Algebra R C]
variable {R C}
open GlobalTheory.CechPic
namespace GlobalTheory.DualApprox
theorem _root_.solution (X : Over (Sp R)) [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (s : Finset C) (c c' : Pic (X ⊗ stage R C s).left)
    (h : CechPic.pull (X ◁ toStage R C s).left c = CechPic.pull (X ◁ toStage R C s).left c') :
    ∃ (t : Finset C) (hst : s ⊆ t),
      CechPic.pull (X ◁ stageMap hst).left c = CechPic.pull (X ◁ stageMap hst).left c' := by
  classical
  obtain ⟨L, hL, rfl⟩ := cls_surj c
  obtain ⟨L', hL', rfl⟩ := cls_surj c'
  let ρ : ∀ s : (Finset C)ᵒᵖ, (X ⊗ spO R C).left ⟶ (Spread.bcDiagram X.hom C).obj s := fun s =>
    (Spread.bcCone X.hom C).π.app s
  have w : ∀ {s t} (g : s ⟶ t), ρ s ≫ (Spread.bcDiagram X.hom C).map g = ρ t := fun g =>
    ((Spread.bcCone X.hom C).w g)
  have hc : IsLimit (schemeConeOfFamily _ ρ w) := Spread.isLimitBcCone X.hom C
  have h' : LBIso (L.pull (X ◁ toStage R C s).left) (L'.pull (X ◁ toStage R C s).left) :=
    (cls_eq_iff (pull_isLB hL _) (pull_isLB hL' _)).1 h
  rw [whiskerLeft_toStage_left] at h'
  have e : LBIso (L.pull (ρ (.op s))) (L'.pull (ρ (.op s))) := h'
  obtain ⟨j, f, hf⟩ := exists_lbIso_of_isLimit _ ρ w hc (i := .op s) L L' hL hL' e
  refine ⟨j.unop, f.unop.le, ?_⟩
  rw [whiskerLeft_stageMap_left]
  exact (cls_eq_iff (pull_isLB hL _) (pull_isLB hL' _)).2 hf
end GlobalTheory.DualApprox
