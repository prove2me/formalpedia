-- Prove2me | solution 1 for GlobalTheory.AbLocusPol.exists_polAV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:26:05.094139+00:00
-- url     : https://prove2.me/submissions/7e80e9b3-6429-4c54-88bf-8cf80eb6cba5

import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_67.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndIsPrincipalPol
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalPointClosedPointImage
import Definitions.hex_a3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCover
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KernelTrivialOfEveryPointCovered
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalBaseCharZeroSections
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_24.hex_64.Thm_GlobalTheory_ArcData_exists_sab
import Theorems.hex_5e.hex_c3.Thm_GlobalTheory_CoverGlue_relAmple_of_cover
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_12.hex_8b.Thm_GlobalTheory_FullPoint_exists_sab
import Theorems.hex_79.hex_c8.Thm_GlobalTheory_GenFan_Tri_exists_sab
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9f.hex_75.Thm_GlobalTheory_IsAffineQuotient_isOpenMap
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_KTrivGlob_exists_open
import Theorems.hex_b3.hex_14.Thm_GlobalTheory_KTrivGlob_kTriv_of_forall_point
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_Retract_connectedSpace
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_96.hex_32.Thm_GlobalTheory_SecLift_exists_open
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_TorusImage_exists_open
import Theorems.hex_ee.hex_96.Thm_GlobalTheory_TransPullCompare_Rel_isGen_iff
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_4b.hex_da.Thm_GlobalTheory_VertVanish_exists_open
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_ZJ_GenericSplit_exists_open
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
open GlobalTheory GlobalTheory.AbLocusPol
namespace GlobalTheory.AbLocusPol
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (T : Scheme.{0}) [IsIntegral T] [IsLocallyNoetherian T], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme T → CharZero Γ(T, ⊤) → ∀ b : T ⟶ Z.X, (∀ w : T, b w ∈ abLocus Z.t.G) → ∃ (Q : Out.PolAV T) (θ : Q.A.left ⟶ Z.t.G.left), IsGrpPullback Q.A Z.t.G b θ ∧ LBIso (Z.t.PP.L.pull θ) Q.L := by
  intro E _ _ _ H Dw l Xo c Z T _ _ _ _ b hb
  have hg : Set.range b ⊆ abLocus Z.t.G := by
    rintro _ ⟨w, rfl⟩
    exact hb w
  obtain ⟨t, ⟨m⟩⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_sab b Z.t
  choose V hx hV using GlobalTheory.VertVanish.exists_open Z hg m
  choose u n using fun x : T => ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_sab (V x).ι t
  have hU : iSup V = ⊤ := top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  have hloc := fun x : T => hV x _ _ (u x) (n x).some fun q => q.2
  have hp : IsProper t.G.hom := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsProper) V hU fun x => ?_
    have h := (hloc x).1
    have e := (n x).some.cart.1.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict t.G.hom (V x)).flip
    rw [← e] at h
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).1 h
  have hG : IsAbelianScheme t.G := ⟨t.comm, t.semi.smooth, hp, t.semi.geomConnected⟩
  have hAb : ∀ x, IsAbelianScheme (u x).G := fun x =>
    ⟨(u x).comm, (u x).semi.smooth, (hloc x).1, (u x).semi.geomConnected⟩
  have hiso : ∀ x, LBIso (u x).PP.L (t.PP.L.pull (n x).some.φ) := fun x => by
    obtain ⟨w, hw, -⟩ := (n x).some.lin
    exact ⟨w, hw⟩
  have hA : Out.RelAmple t.G t.PP.L :=
    GlobalTheory.CoverGlue.relAmple_of_cover T T V t.G (fun x => (u x).G) (fun x => (n x).some.φ) hU
      (fun x => (n x).some.cart) t.PP.L (fun x => (u x).PP.L) t.PP.isLB (fun x => (u x).PP.isLB) hiso hG hAb
      (fun x => (hloc x).2.1)
  have hK : Out.KTriv t.G t.PP.L :=
    GlobalTheory.KTrivGlob.kTriv_of_forall_point GlobalTheory.firstFiveLaws.1 E H T t hp hA fun x =>
      ⟨_, (V x).ι, u x, (n x).some, ⟨⟨x, hx x⟩, rfl⟩, (hloc x).2.2⟩
  have := t.semi.smooth
  have := t.semi.geomConnected
  have : ConnectedSpace t.G.left := GeometricallyConnected.connectedSpace t.G.hom t.G.hom.isOpenMap
  obtain ⟨x₀⟩ : Nonempty T := inferInstance
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected t.G.hom (eSec t.G x₀)
  obtain ⟨-, ws, gs', -⟩ := t.sym
  obtain ⟨w, g, -⟩ := m.lin
  refine ⟨{ A := t.G, g := d, smoothDim := hd, L := t.PP.L, isLB := t.PP.isLB, ample := hA, ktriv := hK,
            isAb := hG, rigid := ⟨t.PP.rig, t.PP.rigGen⟩,
            sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }, m.φ, m.cart, ?_⟩
  have h : LBIso t.PP.L (Z.t.PP.L.pull m.φ) := ⟨w, g⟩
  exact h.symm
end GlobalTheory.AbLocusPol
