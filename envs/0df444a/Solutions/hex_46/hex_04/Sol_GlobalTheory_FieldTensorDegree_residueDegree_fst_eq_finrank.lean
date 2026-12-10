-- Prove2me | solution 1 for GlobalTheory.FieldTensorDegree.residueDegree_fst_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:21.326522+00:00
-- url     : https://prove2.me/submissions/dddf483d-f0f4-4c3d-9a3d-7b697147ecaa

import Mathlib
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeFstEqFinrank
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d9.hex_42.Thm_GlobalTheory_ProjDrop_deg_comp
import Theorems.hex_06.hex_e9.Thm_GlobalTheory_ProjDrop_deg_eq_of_fieldPoint
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory GlobalTheory.FieldTensorDegree
namespace GlobalTheory.FieldTensorDegree
theorem _root_.solution {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (t : ↑(Limits.pullback f g)) (hF : IsField (Scheme.Pullback.Triplet.ofPoint t).tensor) :
    (Limits.pullback.fst f g).residueDegree t =
      @Module.finrank (X.residueField (Scheme.Pullback.Triplet.ofPoint t).x)
        (Scheme.Pullback.Triplet.ofPoint t).tensor _ _
        (Scheme.Pullback.Triplet.ofPoint t).tensorInl.hom.toModule := by
  set T := Scheme.Pullback.Triplet.ofPoint t with hT
  letI : Field T.tensor := hF.toField
  have e1 : (pullback.fst f g).residueFieldMap t = T.tensorInl ≫ Scheme.Pullback.ofPointTensor t := by
    exact (pushout.inl_desc _ _ (Scheme.Pullback.residueFieldCongr_inv_residueFieldMap_ofPoint t)).symm
  have h1 : (pullback.fst f g).residueDegree t =
      ProjDrop.deg T.tensorInl.hom * ProjDrop.deg (Scheme.Pullback.ofPointTensor t).hom := by
    rw [← ProjDrop.deg_comp]
    show ProjDrop.deg ((pullback.fst f g).residueFieldMap t).hom = _
    rw [e1]; rfl
  let m : Spec (CommRingCat.of T.tensor) ⟶ pullback f g := T.SpecTensorTo
  let P := Scheme.SpecToEquivOfField T.tensor (pullback f g) m
  have hm : Spec.map P.2 ≫ (pullback f g).fromSpecResidueField P.1 = m :=
    (Scheme.SpecToEquivOfField T.tensor (pullback f g)).symm_apply_apply m
  have h : (Spec.map P.2 ≫ (pullback f g).fromSpecResidueField P.1) ≫ pullback.fst f g =
      Spec.map T.tensorInl ≫ X.fromSpecResidueField T.x := by
    rw [hm]; exact T.specTensorTo_fst
  obtain ⟨-, h2⟩ := ProjDrop.deg_eq_of_fieldPoint (pullback.fst f g) P.1 T.x P.2 T.tensorInl h
  have hP : P.1 = t := by
    have : P.1 = m (IsLocalRing.closedPoint T.tensor) := rfl
    rw [this, Subsingleton.elim (IsLocalRing.closedPoint T.tensor) (Scheme.Pullback.SpecOfPoint t)]
    exact Scheme.Pullback.SpecTensorTo_SpecOfPoint t
  rw [show (pullback.fst f g).residueDegree P.1 = (pullback.fst f g).residueDegree t from
    congrArg _ hP] at h2
  show _ = ProjDrop.deg T.tensorInl.hom
  rw [h1] at h2 ⊢
  rcases Nat.eq_zero_or_pos (ProjDrop.deg T.tensorInl.hom) with h0 | hpos
  · rw [h0, zero_mul]
  · rw [mul_assoc] at h2
    have hbc : ProjDrop.deg (Scheme.Pullback.ofPointTensor t).hom * ProjDrop.deg P.2.hom = 1 :=
      (Nat.mul_eq_left hpos.ne').mp h2.symm
    rw [Nat.eq_one_of_mul_eq_one_right hbc, mul_one]
end GlobalTheory.FieldTensorDegree
