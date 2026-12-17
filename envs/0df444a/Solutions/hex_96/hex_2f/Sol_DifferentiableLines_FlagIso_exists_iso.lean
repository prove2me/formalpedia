-- Prove2me | solution 1 for DifferentiableLines.FlagIso.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:36:16.856512+00:00
-- url     : https://prove2.me/submissions/0c508394-a02f-4342-a1ae-eb605f43f4c7

import Definitions.hex_67.hex_bf.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_InitSpanEqOfTri
import Definitions.hex_a4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellsFramesTriangularStatement
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellFramesLastStepEigenmodulesStatement
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFlagBundlePreimageModuliStatement
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePointsEqOfSameStepsLocalRingStatement
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesFramedPointOfUnitTriangularChartStatement
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_ae.hex_22.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FlagModelProjectiveEmbedding
import Theorems.hex_7f.hex_4b.Thm_DifferentiableLines_FlagIso_step_congr
import Theorems.hex_35.hex_4f.Thm_DifferentiableLines_FlagIso_dense_interior
import Theorems.hex_e6.hex_33.Thm_DifferentiableLines_FlagIso_eq_of_step
import Theorems.hex_5c.hex_c4.Thm_DifferentiableLines_FlagIso_Rel_step_eq
import Theorems.hex_c8.hex_6c.Thm_DifferentiableLines_FlagIso_exists_glue
import Theorems.hex_e2.hex_4a.Thm_DifferentiableLines_FlagIso_exists_local
import Theorems.hex_84.hex_b3.Thm_DifferentiableLines_FlagIso_exists_y
import Theorems.hex_fc.hex_ee.Thm_DifferentiableLines_FlagIso_hom_ext_local
import Theorems.hex_d8.hex_0e.Thm_DifferentiableLines_FlagIso_isIso_of_normal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_4f.hex_a8.Thm_GlobalTheory_Conv_exists_chart_of_isLocalRing
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_FlagMod_Frames_step_eq
import Theorems.hex_82.hex_c4.Thm_GlobalTheory_FlagMod_exists_chart_of_isLocalRing
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2a.hex_19.Thm_GlobalTheory_LogKS_dense_interior
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_52.hex_ac.Thm_GlobalTheory_PointQuot_hom_ext_local
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_SS_PlacesExt_exists_local
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_27.hex_38.Thm_GlobalTheory_SchemeHomsFromPoints_exists_local
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_16.Thm_GlobalTheory_T_dense_flagBundle_preimage_moduli
import Theorems.hex_cf.hex_d6.Thm_GlobalTheory_T_flagBundle_points_eq_of_same_steps_localRing
import Theorems.hex_32.hex_5e.Thm_GlobalTheory_T_flagCellFrameChangeTriangular_of_cells
import Theorems.hex_07.hex_99.Thm_GlobalTheory_T_flagCellFrames_lastStep_eigenmodules
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_41.hex_95.Thm_GlobalTheory_locallyQuasiFinite_of_finite_geometric_points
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
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DifferentiableLines DifferentiableLines.FlagIso
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str pm)
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.CompHS
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {S : Type} [CommRing S]
variable {p : Proj (RingHom.id c.F)} {A : Atlas Y p} {Z : Scheme.{0}} {π : Z ⟶ Y.X}
  {g : ∀ en : En Dw.mult, Z ⟶ PSpace c.F (plN A.N en.1)}
  {κ : ∀ b, Pm Dw.mult → (Sp (CR Dw.mult (A.V b)) ⟶ Z)} [∀ b w, IsOpenImmersion (κ b w)] (hZ : Cells A π g κ)
  (ht : FlagCellFrameChangeTriangular hZ)
include hZ
namespace DifferentiableLines.FlagIso
theorem _root_.solution (M : FlagModel Y) : ∃ h : M.YY ⟶ Z, IsIso h ∧ h ≫ π = M.π := by
  have ht := GlobalTheory.T.flagCellFrameChangeTriangular_of_cells E H Dw l Xo c Y p A Z π g κ hZ
  have hT := GlobalTheory.T.flagCellFrames_lastStep_eigenmodules E H Dw l Xo c Y p A Z π g κ hZ ht
  have hu := GlobalTheory.T.flagBundle_points_eq_of_same_steps_localRing E H Dw l Xo c Y p A Z π g κ hZ ht
  obtain ⟨h, hR⟩ := exists_glue (fun S _ _ z z' => Rel hZ ht M.toFlagCover z z')
    (fun S _ _ t z z' h h' => hu S z z' _ h.1 h'.1 fun σ i => (h.2 σ i).trans (h'.2 σ i).symm)
    (exists_local hZ ht M.toFlagCover)
  have hπ : h ≫ π = M.π := hom_ext_local fun S _ _ t => (Category.assoc _ _ _).symm.trans (hR S t).1
  have two : ∀ (S : Type) [CommRing S] [IsLocalRing S] (z z' : Sp S ⟶ M.YY), z' ≫ h = z ≫ h →
      ∃ hx : z' ≫ M.π = z ≫ M.π, ∀ σ i, M.F.step z' hx σ i = M.F.step z rfl σ i := fun S _ _ z z' e => by
    have hx : z' ≫ M.π = z ≫ M.π := by rw [← hπ, ← Category.assoc, e, Category.assoc]
    refine ⟨hx, fun σ i => ?_⟩
    rw [← (hR S z').step_eq hZ ht hx ((hR S z').1.trans hx), ← (hR S z).step_eq hZ ht rfl (hR S z).1]
    exact step_congr _ e _ _ σ i
  refine ⟨h, ?_, hπ⟩
  have := hZ.proper
  have : IsProper (h ≫ π) := hπ ▸ M.proper
  have : IsProper h := IsProper.of_comp h π
  have : LocallyQuasiFinite h := GlobalTheory.locallyQuasiFinite_of_finite_geometric_points h fun Ω _ _ y => by
    rcases isEmpty_or_nonempty {x : Spec (.of Ω) ⟶ M.YY // x ≫ h = y} with h0 | ⟨⟨z, hz⟩⟩
    · infer_instance
    · exact ((M.fin Ω z).subset fun z' (hz' : z' ≫ h = y) => two Ω z z' (hz'.trans hz.symm)).to_subtype
  have : IsProper Y.s := projProper _ _ _ Y.proj
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (π ≫ Y.s)
  have : IsReduced M.YY := isReduced_flag M.toFlagCover
  refine isIso_of_normal h hZ.normal (π ⁻¹ᵁ LogKS.interior Y)
    (dense_interior π (GlobalTheory.T.dense_flagBundle_preimage_moduli E H Dw l Xo c Y p A Z π g κ hZ)) ?_ (fun W a a' ha e => ?_) fun w hw => ?_
  · rw [← Scheme.Hom.comp_preimage, hπ]
    exact dense_interior M.π M.dense
  · refine hom_ext_local fun S _ _ t => ?_
    obtain ⟨hx, hs⟩ := two S (t ≫ a) (t ≫ a') (by rw [Category.assoc, Category.assoc, e])
    refine (eq_of_step M.toFlagCover _ _ hx (fun q _ => ?_) hs).symm
    have := ha (t q)
    rw [← hπ]
    exact this
  · let K : Type := Z.residueField w
    let t : Sp K ⟶ Z := Z.fromSpecResidueField w
    have hi : ⊤ ≤ (t ≫ π) ⁻¹ᵁ LogKS.interior Y := fun q _ => by
      have e : t q = w := Scheme.fromSpecResidueField_apply w q
      change π (t q) ∈ LogKS.interior Y
      rw [e]
      exact hw
    obtain ⟨_, y, hy, hx⟩ := exists_y _ hi
    obtain ⟨k', hk'⟩ := exists_chart_of_isLocalRing (cellFrames hZ ht).cover t
    obtain ⟨Q, hQ⟩ := hT.exists_chartFr hy hx k' hk'
    have hl' := hQ.lies
    have hl := M.lies_ptY Q
    obtain ⟨k, hk⟩ := exists_chart_of_isLocalRing M.F.cover (M.ptY Q)
    have e : M.ptY Q ≫ h = t := hu K _ _ _ ((hR K _).1.trans hl.1) hl'.1 fun σ i => by
      rw [(hR K _).step_eq hZ ht hl.1, ← hl.initSpan_eq hk hl.1 rfl, hl'.initSpan_eq hk' hl'.1 rfl]
    let q : Sp K := IsLocalRing.closedPoint K
    refine ⟨M.ptY Q q, ?_⟩
    rw [← Scheme.Hom.comp_apply, e]
    exact Scheme.fromSpecResidueField_apply w _
end DifferentiableLines.FlagIso
