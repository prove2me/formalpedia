-- Prove2me | solution 1 for GlobalTheory.KeyTheta.ratio_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:05:13.319722+00:00
-- url     : https://prove2.me/submissions/96e16106-806a-4b40-a8fd-658ba6fc249d

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnOfPowOne
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibre
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_ZH_FormCount_valR_appLE
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.KeyTheta
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : ZH.RatModel o Ω) (δ : LB M.Z) {I : Type} (t : I → δ.Sec) (th : I → Ω), ZM.SecCoord δ t M.pt th → ∀ (a b : I) (k l : δ.ι) (M₀ : M.Z.Opens), (M₀ : Set M.Z).Nonempty → M₀ ≤ M.Z.basicOpen ((t a).f k) → M₀ ≤ M.Z.basicOpen ((t b).f l) → ∀ u : Γ(M.Z, M₀), (∀ j, resG M.Z (inf_le_left : M₀ ⊓ δ.U j ≤ M₀) u * resG M.Z (inf_le_right : M₀ ⊓ δ.U j ≤ δ.U j) ((t a).f j) = resG M.Z (inf_le_right : M₀ ⊓ δ.U j ≤ δ.U j) ((t b).f j)) → th a ≠ 0 ∧ th b ≠ 0 ∧ valF M.pt M₀ u = th b / th a := by
  intro o Ω _ _ _ M δ I t th hsc a b k l M₀ hne hk hl u hu
  obtain ⟨τ, -, hτ⟩ := hsc
  have hV : ∀ m : δ.ι, M₀ ≤ δ.U m → ⊤ ≤ (𝟙 (Sp Ω)) ⁻¹ᵁ (δ.pull M.pt).U (fun _ => m) := fun m hm x _ =>
    Set.mem_iInter.2 fun _ => M.top_le_preimage_pt (hne.mono hm) (x := x) trivial
  have key : ∀ (i : I) (m : δ.ι), M₀ ≤ δ.U m → valF M.pt (δ.U m) ((t i).f m) =
      th i * valR (𝟙 (Sp Ω)) _ (τ.s (fun _ => m)).val := by
    intro i m hm
    have hw : (δ.pull M.pt).U (fun _ => m) ≤ M.pt ⁻¹ᵁ δ.U m := LB.wchart_le δ _ _ PUnit.unit
    have h := congrArg (valR (𝟙 (Sp Ω)) _) (hτ i (fun _ => m) hw)
    rw [GlobalTheory.Points.valR_appLE _ _ _ (hV m hm), Category.id_comp, GlobalTheory.Points.valR_mul _ _ (hV m hm),
      GlobalTheory.Points.valR_res _ _ (hV m hm)] at h
    have hs : valR (𝟙 (Sp Ω)) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom (th i)) = th i := by
      have := GlobalTheory.Points.valR_specMap (𝟙 (CommRingCat.of Ω)) (th i)
      rw [Spec.map_id] at this
      exact this
    rw [hs] at h
    exact h
  have cne : ∀ m : δ.ι, M₀ ≤ δ.U m → valR (𝟙 (Sp Ω)) _ (τ.s (fun _ => m)).val ≠ 0 := by
    intro m hm
    rw [GlobalTheory.Points.valR_eq _ _ (hV m hm)]
    exact ((τ.s _).isUnit.map _).ne_zero
  have hMk : M₀ ≤ δ.U k := hk.trans (M.Z.basicOpen_le _)
  have hMl : M₀ ≤ δ.U l := hl.trans (M.Z.basicOpen_le _)
  have unitVal : ∀ (i : I) (m : δ.ι), M₀ ≤ M.Z.basicOpen ((t i).f m) → valF M.pt (δ.U m) ((t i).f m) ≠ 0 := by
    intro i m hm
    have hp : ⊤ ≤ M.pt ⁻¹ᵁ δ.U m := M.top_le_preimage_pt (hne.mono (hm.trans (M.Z.basicOpen_le _)))
    have hb := M.top_le_preimage_pt (hne.mono hm)
    exact ((GlobalTheory.Points.le_preimage_basicOpen_iff M.pt hp _).1 hb).ne_zero
  have ha : th a ≠ 0 := fun h0 => unitVal a k hk (by rw [key a k hMk, h0, zero_mul])
  have hb : th b ≠ 0 := fun h0 => unitVal b l hl (by rw [key b l hMl, h0, zero_mul])
  refine ⟨ha, hb, ?_⟩
  have hne' : ((M₀ ⊓ δ.U k : M.Z.Opens) : Set M.Z).Nonempty := by
    rw [inf_eq_left.2 hMk]; exact hne
  have h := congrArg (valF M.pt (M₀ ⊓ δ.U k)) (hu k)
  change valR M.pt _ (_ * _) = _ at h
  rw [GlobalTheory.Points.valR_mul _ _ (M.top_le_preimage_pt hne')] at h
  change valF M.pt _ _ * valF M.pt _ _ = valF M.pt _ _ at h
  rw [M.valF_resG _ hne', M.valF_resG _ hne', M.valF_resG _ hne', key a k hMk, key b k hMk] at h
  have hc := cne k hMk
  rw [eq_div_iff ha]
  exact mul_right_cancel₀ hc (by rw [← h]; ring)
end GlobalTheory.KeyTheta
