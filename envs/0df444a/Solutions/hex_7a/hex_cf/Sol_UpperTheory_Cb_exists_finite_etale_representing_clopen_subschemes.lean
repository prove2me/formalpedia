-- Prove2me | solution 1 for UpperTheory.Cb.exists_finite_etale_representing_clopen_subschemes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:41:03.440145+00:00
-- url     : https://prove2.me/submissions/cc3b5ed0-4741-4d34-add1-ebe2694076ee

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_85.hex_d8.Def_Development_AutomorphicArithmetic_RepresentationRank_RepOfRank
import Definitions.hex_c9.hex_af.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepPullback
import Definitions.hex_53.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ClopRepFiniteEtaleOfConstantRank
import Definitions.hex_61.hex_cb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfClopRepOfRank
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopRepOfRankOfLocallyNoetherian
import Definitions.hex_f8.hex_84.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsFiniteEtaleRepresentingClopenSubschemes
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_20.hex_ae.Thm_UpperTheory_clopRep_finite_etale_of_constant_rank
import Theorems.hex_1a.hex_8f.Thm_UpperTheory_exists_clopRepOfRank_of_locallyNoetherian
import Theorems.hex_d3.hex_c5.Thm_UpperTheory_exists_clopRep_of_clopRepOfRank
import Theorems.hex_c9.hex_36.Thm_UpperTheory_exists_clopRep_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
private theorem UpperTheory.RepresentationRank.finite_etale_of_rep {S : Scheme.{0}} (G Y : Over S) (U : (Y ⊗ G).left.Opens)
    (hf : IsFinite G.hom) (he : Etale G.hom) (hr : UpperTheory.RepresentationRank.Rep G Y U) :
    IsFinite Y.hom ∧ Etale Y.hom := by
  have hfl : Flat G.hom := inferInstance
  have hlc := Scheme.Hom.isLocallyConstant_finrank G.hom
  let W : ℕ → S.Opens := fun n => ⟨G.hom.finrank ⁻¹' {n}, hlc.isOpen_fiber n⟩
  have hW : iSup W = ⊤ := by
    refine top_le_iff.mp fun s _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨G.hom.finrank s, rfl⟩
  have key : ∀ n, IsFinite (pullback.snd Y.hom (W n).ι) ∧ Etale (pullback.snd Y.hom (W n).ι) := by
    intro n
    obtain ⟨U', hU'⟩ := UpperTheory.exists_clopRep_pullback (W n).ι G Y U hr
    have hG' : IsFinite ((Over.pullback (W n).ι).obj G).hom :=
      inferInstanceAs (IsFinite (pullback.snd G.hom (W n).ι))
    have hG'' : Etale ((Over.pullback (W n).ι).obj G).hom :=
      inferInstanceAs (Etale (pullback.snd G.hom (W n).ι))
    refine UpperTheory.clopRep_finite_etale_of_constant_rank _ _ U' n hG' hG'' (fun s => ?_) hU'
    change (pullback.snd G.hom (W n).ι).finrank s = n
    rw [Scheme.Hom.finrank_pullback_snd]
    exact s.2
  constructor
  · have : IsZariskiLocalAtTarget @IsFinite.{0} := by
      set_option backward.isDefEq.respectTransparency.types false in exact inferInstance
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) W hW fun n => ?_
    have h := pullbackRestrictIsoRestrict_hom_morphismRestrict Y.hom (W n)
    have := (key n).1
    have e : Y.hom ∣_ W n = (pullbackRestrictIsoRestrict Y.hom (W n)).inv ≫ pullback.snd Y.hom (W n).ι := by
      rw [← h, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  · have : IsZariskiLocalAtTarget @Etale.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{0})
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Etale) W hW fun n => ?_
    have h := pullbackRestrictIsoRestrict_hom_morphismRestrict Y.hom (W n)
    have := (key n).2
    have e : Y.hom ∣_ W n = (pullbackRestrictIsoRestrict Y.hom (W n)).inv ≫ pullback.snd Y.hom (W n).ι := by
      rw [← h, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace UpperTheory.Cb
theorem _root_.solution :
    ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S), IsFinite G.hom → Etale G.hom → ∃ (Y : Over S) (U : (Y ⊗ G).left.Opens), IsFinite Y.hom ∧ Etale Y.hom ∧ IsClosed (U : Set (Y ⊗ G).left) ∧ ∀ (T : Over S) (V : (T ⊗ G).left.Opens), IsClosed (V : Set (T ⊗ G).left) → ∃! y : T ⟶ Y, (y ▷ G).left ⁻¹ᵁ U = V := by
  intro S _ G hf he
  choose Y U h using UpperTheory.exists_clopRepOfRank_of_locallyNoetherian S G hf he
  obtain ⟨Y', U', hr⟩ := UpperTheory.exists_clopRep_of_clopRepOfRank G hf he Y U h
  obtain ⟨h1, h2⟩ := UpperTheory.RepresentationRank.finite_etale_of_rep G Y' U' hf he hr
  exact ⟨Y', U', h1, h2, hr.1, hr.2⟩
end UpperTheory.Cb
