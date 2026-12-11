-- Prove2me | solution 1 for GlobalTheory.Poinc.HypSExt.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:17:31.73477+00:00
-- url     : https://prove2.me/submissions/c51f84b1-7eb0-438d-9884-3348565f3257

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_3f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubring
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisExtendsNormalAffineC
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_a3.Thm_GlobalTheory_AbelianLimit_abelianScheme_descends_to_fg_subring
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_KeyTf_exists_finiteType_subring_adjoin
import Theorems.hex_76.hex_01.Thm_GlobalTheory_KeyTf_exists_model_of_le
import Theorems.hex_9d.hex_04.Thm_GlobalTheory_LBLimit_lb_descends_to_fg_subring
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_RigCmpPf_eSec_comm
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_RigSymSubring_rigidified_iff
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_RigidBundleGlue_eSec_comm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_SecAff_pull_id
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_SecLimit_pull_id
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f1.hex_62.Thm_GlobalTheory_ZH_FrameNorm_eSec_comm
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_ZH_TorsFrame_eSec_comm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.HypSExt
open GlobalTheory.CechPic
namespace GlobalTheory.Poinc.HypSExt
theorem _root_.solution {R : Type} [CommRing R] (P : PolAV (Sp R)) :
    ∃ (S : Subring R) (B : Over (Sp S)) (_ : GrpObj B) (φ : P.A.left ⟶ B.left) (L : LB B.left),
      Algebra.FiniteType ℤ S ∧ IsAbelianScheme B ∧ IsGrpPullback P.A B (spMap S.subtype) φ ∧ L.IsLB ∧
      Rigidified B L ∧ LBIso P.L (L.pull φ) := by
  obtain ⟨R₀, A₀, _, φ₀, -, ft₀, ab₀, -, H₀⟩ :=
    GlobalTheory.AbelianLimit.abelianScheme_descends_to_fg_subring R P.g P.A ∅ P.isAb P.smoothDim
  have := ab₀.proper
  obtain ⟨F₁, hF₁⟩ := GlobalTheory.LBLimit.lb_descends_to_fg_subring R R₀ _ _ P.A.hom A₀.hom φ₀ P.L H₀.1 P.isLB
  obtain ⟨R₁, h₁, s₁, ft₁⟩ := GlobalTheory.KeyTf.exists_finiteType_subring_adjoin R R₀ F₁ ft₀
  obtain ⟨A₁, _, φ₁, π₁, e₁, G₁, H₁⟩ := GlobalTheory.KeyTf.exists_model_of_le h₁ P.A A₀ φ₀ H₀
  obtain ⟨L₁, lb₁, iso₁⟩ := hF₁ R₁ h₁ s₁ _ A₁.hom π₁ φ₁ G₁.1 e₁ H₁.1.w
  have ab₁ := PolPull.isAbelianScheme_of_isGrpPullback ab₀ G₁
  let e : Sp R₁ ⟶ A₁.left := eSec A₁
  let e' : Sp R ⟶ P.A.left := eSec P.A
  have he : e ≫ A₁.hom = 𝟙 _ := Over.w η[A₁]
  have hee : e' ≫ φ₁ = spMap R₁.subtype ≫ e := PolBaseChange.eSec_comm H₁
  have hc : cls P.L P.isLB = pull φ₁ (cls L₁ lb₁) := (cls_eq_iff P.isLB (pull_isLB lb₁ φ₁)).2 iso₁
  have h0 : pull e' (cls P.L P.isLB) = 0 := (GlobalTheory.RigSymSubring.rigidified_iff P.isLB).1 P.rigid
  obtain ⟨L, hL, eL⟩ := cls_surj (cls L₁ lb₁ - pull A₁.hom (pull e (cls L₁ lb₁)))
  refine ⟨R₁, A₁, inferInstance, φ₁, L, ft₁, ab₁, H₁, hL, (GlobalTheory.RigSymSubring.rigidified_iff hL).2 ?_,
    (cls_eq_iff P.isLB (pull_isLB hL φ₁)).1 ?_⟩
  · change pull e (cls L hL) = 0
    rw [eL, map_sub, ← pull_comp, he, pull_id, sub_self]
  · rw [cls_pull hL, eL, map_sub, ← hc, ← pull_comp, H₁.1.w, pull_comp, ← pull_comp (spMap R₁.subtype), ← hee,
      pull_comp, ← hc, h0, map_zero, sub_zero]
end GlobalTheory.Poinc.HypSExt
