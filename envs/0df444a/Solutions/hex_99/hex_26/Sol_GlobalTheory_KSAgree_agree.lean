-- Prove2me | solution 1 for GlobalTheory.KSAgree.agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:25:14.594749+00:00
-- url     : https://prove2.me/submissions/6d1725e2-d1d9-4a07-a5bf-05a1e2798503

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpen
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffine
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidChartDualNumberDeformationStatement
import Definitions.hex_c3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisExtendsToAffineOpenStatement
import Definitions.hex_ed.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCoefficientsUniqueAffineOpenStatement
import Definitions.hex_ce.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerCompat
import Theorems.hex_7c.hex_ce.Thm_GlobalTheory_KSAgree_res_comp
import Theorems.hex_47.hex_28.Thm_GlobalTheory_KSAgree_der_compat
import Theorems.hex_dd.hex_ed.Thm_GlobalTheory_KSAgree_tan_res
import Theorems.hex_eb.hex_08.Thm_GlobalTheory_KSAgree_comb_res
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_24.hex_99.Thm_GlobalTheory_LogDerLoc_exists_logDer_basicOpen
import Theorems.hex_29.hex_12.Thm_GlobalTheory_LogKSLoc_isKS_basicOpen
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_RelBasis_comb_res
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SheafLES_res_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_T_rigid_chart_dual_number_deformation
import Theorems.hex_af.hex_9b.Thm_GlobalTheory_T_tangent_basis_extends_to_affine_open
import Theorems.hex_1c.hex_48.Thm_GlobalTheory_T_tangent_coefficients_unique_affine_open
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_98.hex_3a.Thm_P2M_GlobalTheory_ArcBaseChange_spMap_comp__a94d35b87423
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_9e.hex_09.Thm_P2M_GlobalTheory_KeyRoot_spMap_comp__dd2a06338b55
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_d3.hex_53.Thm_P2M_GlobalTheory_LogKSLoc_dualMap_comp__a920456c6db9
import Theorems.hex_81.hex_14.Thm_P2M_GlobalTheory_LogKSLoc_spMap_comp__c6156e76fd91
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_f1.hex_a5.Thm_P2M_GlobalTheory_TorsSplitField_spMap_comp__d6a8a79d4dad
import Theorems.hex_ed.hex_ca.Thm_P2M_GlobalTheory_TorsionUnram_spMap_comp__2ee7210ab041
import Theorems.hex_7e.hex_d8.Thm_P2M_GlobalTheory_ZH_ClosLift_spMap_comp__f593b0b50e26
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSAgree
namespace GlobalTheory.KSAgree
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)), 1 ≤ Dw.p + Dw.q → SmoothOfRelativeDimension Dw.dim (genStr Y) → ReciprocityTheory.AnForm.R.FinalTheorems.Snc (genBdIdeal Y) → (∀ x ∈ genBd Y, IsClosed ({x} : Set (gen Y)) → HasRigidChart Y x) → ∀ (U : Y.X.affineOpens) (n : ℕ) (v : Fin n → (Sp (DualNumber Γ(Y.X, U.1)) ⟶ Y.t.G.left)) (A : 𝓞 E → Matrix (Fin n) (Fin n) Γ(Y.X, U.1)), (∀ i, IsTanAtG Y.t (chart U) (v i)) → (∀ w, IsTanAtG Y.t (chart U) w → ∃! cf : Fin n → Γ(Y.X, U.1), IsCombAtG Y.t (chart U) v cf w) → (∀ a i, IsCombAtG Y.t (chart U) v (A a i) (v i ≫ (Y.t.act.act a).left)) → ∀ D : logDer Y.s (Scheme.IdealSheafData.vanishingIdeal (interior Y).compl) U, ∀ (f g : Γ(Y.X, U.1)) (DWf : Derivation ℤ Γ(Y.X, (Y.X.affineBasicOpen f).1) Γ(Y.X, (Y.X.affineBasicOpen f).1)) (DWg : Derivation ℤ Γ(Y.X, (Y.X.affineBasicOpen g).1) Γ(Y.X, (Y.X.affineBasicOpen g).1)), (∀ r, DWf ((Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le f)).op).hom r) = (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le f)).op).hom (D.1 r)) → (∀ r, DWg ((Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le g)).op).hom r) = (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le g)).op).hom (D.1 r)) → ∀ (Θf : Matrix (Fin n) (Fin n) Γ(Y.X, (Y.X.affineBasicOpen f).1)) (Θg : Matrix (Fin n) (Fin n) Γ(Y.X, (Y.X.affineBasicOpen g).1)), IsKS Y.t (interior Y) (Y.X.affineBasicOpen f) (fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le f)).op).hom) ≫ v i) DWf Θf → IsKS Y.t (interior Y) (Y.X.affineBasicOpen g) (fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le g)).op).hom) ≫ v i) DWg Θg → (Y.X.presheaf.map (homOfLE (inf_le_left : Y.X.basicOpen f ⊓ Y.X.basicOpen g ≤ Y.X.basicOpen f)).op).hom.mapMatrix Θf = (Y.X.presheaf.map (homOfLE (inf_le_right : Y.X.basicOpen f ⊓ Y.X.basicOpen g ≤ Y.X.basicOpen g)).op).hom.mapMatrix Θg := by
  intro E _ _ _ H Dw l Xo c Y h1 h2 h3 h4 U n v A hv hb hA D f g DWf DWg hDf hDg Θf Θg hKf hKg
  let P : Y.X.affineOpens := ⟨Y.X.basicOpen f ⊓ Y.X.basicOpen g, by
    rw [← Scheme.basicOpen_mul]; exact (Y.X.affineBasicOpen (f * g)).2⟩
  have hPU : P.1 ≤ U.1 := inf_le_left.trans (Y.X.basicOpen_le f)
  have hPf : P.1 ≤ (Y.X.affineBasicOpen f).1 := inf_le_left
  have hPg : P.1 ≤ (Y.X.affineBasicOpen g).1 := inf_le_right
  have hPf' : P.1 = Y.X.basicOpen ((Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le f)).op).hom g) :=
    (Scheme.basicOpen_res _ _ _).symm
  have hPg' : P.1 = Y.X.basicOpen ((Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le g)).op).hom f) := by
    rw [Scheme.basicOpen_res]; exact inf_comm _ _
  have hPUf : P.1 = Y.X.basicOpen (f * g) := (Scheme.basicOpen_mul _ _ _).symm
  obtain ⟨DP, hDPmem, hDP⟩ := GlobalTheory.LogDerLoc.exists_logDer_basicOpen Y.X _ Y.s _ U P hPU (f * g) hPUf D.1 D.2
  have cf := der_compat U f P.1 hPf hPU D.1 DWf DP hDf hDP
  have cg := der_compat U g P.1 hPg hPU D.1 DWg DP hDg hDP
  have kf := GlobalTheory.LogKSLoc.isKS_basicOpen E H Y.X Y.t (interior Y) _ P hPf _ hPf' n _ DWf DP Θf cf hKf
  have kg := GlobalTheory.LogKSLoc.isKS_basicOpen E H Y.X Y.t (interior Y) _ P hPg _ hPg' n _ DWg DP Θg cg hKg
  have fr : ∀ {V : Y.X.Opens} (hV : V ≤ U.1) (hPV : P.1 ≤ V) (i : Fin n),
      spMap (dualMap (Y.X.presheaf.map (homOfLE hPV).op).hom) ≫
        spMap (dualMap (Y.X.presheaf.map (homOfLE hV).op).hom) ≫ v i =
      spMap (dualMap (Y.X.presheaf.map (homOfLE hPU).op).hom) ≫ v i := by
    intro V hV hPV i
    rw [← Category.assoc, GlobalTheory.LogKSLoc.spMap_comp', GlobalTheory.LogKSLoc.dualMap_comp', res_comp]
  rw [show (fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE hPf).op).hom) ≫
      spMap (dualMap (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le f)).op).hom) ≫ v i) =
      fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE hPU).op).hom) ≫ v i from funext (fr _ hPf)] at kf
  rw [show (fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE hPg).op).hom) ≫
      spMap (dualMap (Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le g)).op).hom) ≫ v i) =
      fun i => spMap (dualMap (Y.X.presheaf.map (homOfLE hPU).op).hom) ≫ v i from funext (fr _ hPg)] at kg
  exact GlobalTheory.T.rigid_chart_dual_number_deformation E H Dw l Xo c Y h1 h2 h3 h4 P n _ (fun a => (Y.X.presheaf.map (homOfLE hPU).op).hom.mapMatrix (A a))
    (fun i => tan_res E H Y.X Y.t U P hPU _ (hv i))
    (fun w hw => by
      obtain ⟨cf, hcf⟩ := GlobalTheory.T.tangent_basis_extends_to_affine_open E H Y.X Y.t U P hPU (f * g) hPUf n v hv hb w hw
      exact ⟨cf, hcf, fun cf' h => GlobalTheory.T.tangent_coefficients_unique_affine_open E H Y.X Y.t U P hPU (f * g) hPUf n v hv hb cf' cf w h hcf⟩)
    (fun a i => by
      have := comb_res E H Y.X Y.t U P hPU n v (A a i) _ (hA a i)
      rw [Category.assoc]; exact this)
    ⟨DP, hDPmem⟩ _ _ kf kg
end GlobalTheory.KSAgree
