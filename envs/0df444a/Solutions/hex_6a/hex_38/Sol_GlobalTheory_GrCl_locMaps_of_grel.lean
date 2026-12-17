-- Prove2me | solution 1 for GlobalTheory.GrCl.locMaps_of_grel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:42.081571+00:00
-- url     : https://prove2.me/submissions/a88082fb-bee6-4ec6-9ee0-b050a436dc86

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepHoldsPullbackStatement
import Definitions.hex_76.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierMatrixTransferStatement
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasRefinement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4c.hex_7f.Thm_GlobalTheory_ArcPointDescent_point_eq
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_ArcPoint_exists_point
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_BoxSection_exists_point
import Theorems.hex_fc.hex_22.Thm_GlobalTheory_DRFlag_Atlas_FlagAt_exists_point
import Theorems.hex_de.hex_42.Thm_GlobalTheory_DRFlag_Atlas_FlagAt_exists_up
import Theorems.hex_12.hex_35.Thm_GlobalTheory_DRFlag_Atlas_FlagAt_point_eq
import Theorems.hex_68.hex_2b.Thm_GlobalTheory_DRFlag_exists_up
import Theorems.hex_44.hex_62.Thm_GlobalTheory_DRFlag_isMap_iff
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e1.hex_ce.Thm_GlobalTheory_FieldPull_exists_up
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_FormalPoint_exists_point
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a4.hex_e6.Thm_GlobalTheory_GaloisDescent_exists_up
import Theorems.hex_91.hex_8c.Thm_GlobalTheory_GeneratorPull_exists_up
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_GradedBezoutCount_exists_point
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e9.hex_75.Thm_GlobalTheory_KeyBasis_exists_up
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_05.hex_28.Thm_GlobalTheory_LocTriv_exists_point
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_QuotientDescent_Equivariant_exists_up
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_Reg_CellChart_point_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_SS_TorusSlice_exists_point
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_ShapePull_exists_point
import Theorems.hex_c2.hex_e9.Thm_GlobalTheory_SharpAdjoint_exists_point
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_T_carrier_matrix_transfer
import Theorems.hex_28.hex_c5.Thm_GlobalTheory_T_lattice_step_holds_pullback
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_TorsionZero_exists_point
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_TorusGrading_exists_point
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c9.hex_53.Thm_GlobalTheory_UU_UnitCob_exists_point
import Theorems.hex_1d.hex_b5.Thm_GlobalTheory_UU_UnitRigid_exists_point
import Theorems.hex_ea.hex_5c.Thm_GlobalTheory_UnifParts_point_eq
import Theorems.hex_b9.hex_b6.Thm_GlobalTheory_ZH_ConeClosed_exists_point
import Theorems.hex_32.hex_70.Thm_GlobalTheory_ZH_ConePrime_exists_point
import Theorems.hex_83.hex_0c.Thm_GlobalTheory_ZH_LocThetaConv_exists_point
import Theorems.hex_42.hex_75.Thm_GlobalTheory_ZH_SecProp_exists_point
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_ZM_PELRep_exists_point
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_ZM_SFam_exists_point
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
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
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
namespace GlobalTheory.GrCl
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (t : Step Y i₀) (Z : Mdl Y i₀) (g : Z.X ⟶ t.B.X) (D : LCrd (Y Z.i) Z.π), IsMap Z t.B g → IsLat t Z g D → ∀ (A : Atlas (Y Z.i) Z.π Z.ty) (X' : Scheme.{0}) (f : X' ⟶ Z.X) (q : X' ⟶ PSpace (Z.i.c.V W) (plN D.N t.k)) (ty' : (E →+* ℂ) → Finset ℕ) (A' : Atlas (Y Z.i) (f ≫ Z.π) ty'), (∀ (K : Type) [Field K] (w : Sp K ⟶ Z.X) (u : Vecs Dw (Y Z.i).t K), A.FlagAt w u ↔ Z.FlagAt w u) → GRel D A t.σ t.le f q A' → q ≫ PSpace.str _ _ = f ≫ Z.π ≫ (Y Z.i).s → Lifts (Z.π ≫ (Y Z.i).s) f q → ∀ (Z₁ : Mdl Y i₀) (g₀ : Z₁.X ⟶ Z.X), IsMap Z₁ Z g₀ → t.Holds Z₁ → LocMaps Z₁ A' := by
  intro E _ _ _ H Dw Xo p W Y i₀ hp hpW t Z g D hg hL A X' f q ty' A' hA hR hq hLift Z₁ g₀ hg₀ hH K _ w hw
  obtain ⟨τ, mu, u, hT, hπ, hZ₁, hZ⟩ := ((isMap_iff _ _ _).1 hg₀).2 K w hw
  have hAZ : A.FlagAt (w ≫ g₀) (fun σ j => u σ j ≫ mu.φ) := (hA K _ _).2 hZ
  obtain ⟨y, hyπ, hA'y⟩ := Atlas.FlagAt.exists_point hAZ A'
  have htan : ∀ σ i, IsTanAtG (Y Z.i).t ((y ≫ f) ≫ Z.π) (u σ i ≫ mu.φ) := by
    obtain ⟨a, φ, -, hf, -⟩ := id hA'y
    rw [Category.assoc]
    exact fun σ i => (hf.1 σ i).1
  obtain ⟨U, hU⟩ := exists_up htan
  have hR' := (hR K y U).1 (hU ▸ hA'y)
  have hyf : y ≫ f = w ≫ g₀ := Atlas.FlagAt.point_eq (hU ▸ hR'.1) hAZ (by rw [Category.assoc, hyπ])
  refine ⟨y, ⟨τ, mu, u, hT, hyπ.trans hπ, hZ₁, hA'y⟩, ?_⟩
  intro R _ _ _ _ _ _ z hz
  obtain ⟨α, hα₀⟩ := D.C.cover ((z ≫ g₀) (IsLocalRing.closedPoint R))
  have hα : ⊤ ≤ (z ≫ g₀) ⁻¹ᵁ D.C.B α :=
    ((IsLocalRing.closed_point_mem_iff (U := (z ≫ g₀) ⁻¹ᵁ D.C.B α)).1 hα₀).ge
  have hyz : y ≫ f = spMap (algebraMap R K) ≫ z ≫ g₀ := by rw [hyf, ← hz, Category.assoc]
  have hy : ⊤ ≤ (y ≫ f) ⁻¹ᵁ D.C.B α := by
    rw [hyz]
    exact GlobalTheory.FlagMod.le_preimage_map (z ≫ g₀) hα le_top
  obtain ⟨n', a, a', h₁, h₂, hann⟩ := GlobalTheory.T.lattice_step_holds_pullback E H Dw Xo p W Y i₀ hp hpW t Z g D hg hL Z₁ g₀ hg₀ hH R K z α hα
  obtain ⟨y₀, hy₀, hyq⟩ := GlobalTheory.T.carrier_matrix_transfer _ Z.X X' (Z.π ≫ (Y Z.i).s) D.C D.N t.k D.Em f q hq R K (z ≫ g₀) α hα n' a a' y hy _
    h₁ h₂ hyz (hR'.2 α hy) fun l j hj =>
      hann τ mu u hT (hz ▸ hZ₁) (y ≫ f) hyz hy (U t.σ (Fin.castLE t.le l)) (Fin.castLE t.le l) l.2
        (congrFun (congrFun hU t.σ) (Fin.castLE t.le l)) j hj
  exact hLift R K (z ≫ g₀) y₀ y hy₀ hyz hyq
end GlobalTheory.GrCl
