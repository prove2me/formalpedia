-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowStdPres.exists_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:23:29.561328+00:00
-- url     : https://prove2.me/submissions/c2b6b522-b287-46df-90b6-38f5a04aaf67

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CastGLSymmCastGL
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_f7.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormLevelPrimesIsSplitSet
import Definitions.hex_b9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvReductionMulFlagTranslationMemRowLevelGroupStatement
import Definitions.hex_f8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacterStatement
import Definitions.hex_85.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivRowStageUnitaryStandardAdelicStatement
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalUnitaryEquivRowStageCompatStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRowLevelOfReductionMemLevelGroupStatement
import Definitions.hex_c4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientMapLevelCharacterEquivariant
import Theorems.hex_c4.hex_9c.Thm_GlobalTheory_Mem_R3_RowStdPres_character_trivial_on_reduction_kernel
import Theorems.hex_49.hex_15.Thm_GlobalTheory_Mem_R3_RowStdPres_formRho_colGl
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_Mem_R3_RowStdPres_deco_surj
import Theorems.hex_3a.hex_e9.Thm_GlobalTheory_Mem_R3_RowStdPres_chi_eq
import Theorems.hex_4a.hex_04.Thm_GlobalTheory_Mem_R3_RowStdPres_lev_eq_map
import Theorems.hex_03.hex_0b.Thm_GlobalTheory_Mem_R3_RowStdPres_levE_coe
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8e.hex_ec.Thm_Formalism_L2_Th1_E_ScaledTorsionTransport_transport
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_c2.Thm_Formalism_MainNotions_flipOneThree_Pf_transport
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_DivDual_Dv_inv
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_52.hex_f1.Thm_GlobalTheory_LevTrans_transport
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_7e.hex_4b.Thm_GlobalTheory_Mem_R3_LiftPres_classPresOf_ext
import Theorems.hex_bc.hex_ef.Thm_GlobalTheory_Mem_R3_LiftPres_levE_coe
import Theorems.hex_b7.hex_e1.Thm_GlobalTheory_Mem_R3_LiftPres_transport_ext
import Theorems.hex_1a.hex_8a.Thm_GlobalTheory_Mem_R3_LiftPres_ufGL_ratHom
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_51.hex_f5.Thm_GlobalTheory_T_exists_equiv_rowStage_unitary_standard_adelic
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_T_exists_rational_unitary_equiv_rowStage_compat
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_eb.hex_f7.Thm_GlobalTheory_TopLaw_LevAt_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_91.hex_df.Thm_PI_OpWords_WeightedHomogeneousPolynomialDifferentialWords_chi_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowStdPres
open Formalism.IndefR.Bridge
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.RowStdPres
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r), I.Ok → ValsIn I → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → L.βX = 1 → ∀ (cX : CoefA X.toD7.sp.X') (c : VV X.B.fields.K X.B.wts.sgTrue →ₛₗ[X.B.embLL] cX.W), (∀ (γ : GQ X.toD7.sp.X') (γE : GL (Fin X.toD7.sp.X'.rank) X.toD7.host.E) (g : GL (Fin (X.B.R.N X.B.R.m - 1)) X.B.fields.E), Bridge.IsRatMat X.toD7.sp.X' γ γE → MatEq γE g → ∀ v, c (rhoV X.B.fields.emb X.B.wts.sgTrue g v) = cX.coef.ρ γ (c v)) → LinearIndependent ℂ (fun i => c (bVV X.B.fields.K X.B.wts.sgTrue i)) → Submodule.span ℂ (Set.range fun i => c (bVV X.B.fields.K X.B.wts.sgTrue i)) = ⊤ → (∀ x y, inner ℂ (c x) (c y) = X.B.embLL (pairV X.B.fields.emb X.B.wts.sgTrue 1 x y)) → ∀ t, ∃ P : Bridge.ClassPres (Bridge.ratF X.toD7.sp.X') ((famR X I hX U Xg tr).A.MtildeCSD t) X.toD7.what₂.embLL cX.coef.ρ (levEnv X.toD7.sp.X' L.βX (L.datXt t)).J (levEnv X.toD7.sp.X' L.βX (L.datXt t)).χ, (∀ x, P.coef x = c x) ∧ (∀ c', RowAd.decoAd X I t (P.y c') = (Formalism.L2.Col.mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).outSec.rep c') ∧ ∀ (f : ((famR X I hX U Xg tr).A.MtildeCSD t).Forms) (h : Bridge.Gf X.toD7.sp.X'), P.ext (f : _ → _) h = c ((((Formalism.L2.Col.mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).res (Formalism.L2.Col.mtildeKOk _ _ _ _ hX)).symm f).1 (RowAd.decoAd X I t h)) := by
  intro X px I hX U Xg tr L eG hI hV hL hG hβ cX c hint hli hspan hpair t
  obtain ⟨e, he⟩ := GlobalTheory.T.exists_equiv_rowStage_unitary_standard_adelic X px I hI
  obtain ⟨eΓ, hι, hrat⟩ := GlobalTheory.T.exists_rational_unitary_equiv_rowStage_compat X px I hI e he
  have hS := deco_surj X px I U L hI hL t
  have hJ := lev_eq_map X px I U L eG hI hL hG t e he
  let χ' : colJ X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)
        ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp →* ℂˣ :=
    (levEnv X.toD7.sp.X' L.βX (L.datXt t)).χ.comp (levE e _ _ hJ).toMonoidHom
  let coef : (Formalism.L2.Col.mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).V →ₛₗ[X.B.embLL] cX.W := c
  have hchar : ∀ k : colJ X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp,
      X.B.embLL (((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv.chr
        (Formalism.L2.Col.redH X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp ((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k)) : X.B.fields.Kˣ) : X.B.fields.K) =
        (((χ' k)⁻¹ : ℂˣ) : ℂ) := by
    intro k
    have e1 : RowAd.ptE X ((levE e _ _ hJ k : (levEnv X.toD7.sp.X' L.βX (L.datXt t)).J) : Bridge.Gf X.toD7.sp.X') =
        ((((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k : Formalism.L2.Col.JH X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp) : Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅) :
          GL (Fin (X.B.R.N X.B.R.m - 1)) (X.toD7.host.E ⊗[↥X.toD7.host.F] Formalism.L2.Herm.Af ↥X.toD7.host.F)) := by
      rw [levE_coe, he]
      exact congrArg Subtype.val (colJEquiv_symm_coe X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp k).symm
    have hz : RowAd.ptE X ((levE e _ _ hJ k : (levEnv X.toD7.sp.X' L.βX (L.datXt t)).J) : Bridge.Gf X.toD7.sp.X') ∈
        Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ := by
      rw [e1]; exact (((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k : Formalism.L2.Col.JH X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp) : Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅).2
    have e2 : (⟨_, hz⟩ : Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅) =
        (((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k : Formalism.L2.Col.JH X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp) : Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅) :=
      Subtype.ext e1
    have hg : Formalism.L2.Col.redG X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ⟨_, hz⟩ ∈ ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp := by
      rw [e2]; exact ((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k).2
    have h3 := chi_eq X px I U L eG hI hV hL hG t (levE e _ _ hJ k) hz hg
    have e3 : Formalism.L2.Col.redH X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp ((colJEquiv X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp).symm k) = ⟨_, hg⟩ :=
      Subtype.ext (congrArg (Formalism.L2.Col.redG X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)) e2.symm)
    rw [e3]
    exact h3
  have hK1 : ∀ k : colJ X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp,
      (k : Formalism.L2.Col.UAd X.toD7.sp.cm (X.B.R.N X.B.R.m - 1)) ∈ principalCongruenceSubgroup X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) → χ' k = 1 := by
    intro k hk
    have h4 := (hchar k).symm.trans (character_trivial_on_reduction_kernel (Xf := X.B.fields) (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv
      X.toD7.sp.cm X.B.embLL k hk)
    have h5 : (χ' k)⁻¹ = 1 := Units.ext h4
    exact inv_eq_one.mp h5
  have hgl : ∀ (γ : Formalism.L2.Col.URat X.toD7.sp.cm (X.B.R.N X.B.R.m - 1))
      (k : colJ X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)
        ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp)
      (v : (Formalism.L2.Col.mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).V),
      coef ((Formalism.L2.Col.mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).ρ
      (colGl (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) (γ, k)) v) =
      ((χ' k)⁻¹ : ℂˣ) • (cX.coef.ρ.comp eΓ.toMonoidHom) γ (coef v) := by
    intro γ k v
    refine (congrArg coef (formRho_colGl (Xf := X.B.fields) (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv X.toD7.sp.cm
      (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)) γ k v)).trans ?_
    refine (c.map_smulₛₗ _ _).trans ?_
    obtain ⟨γE, hr, hm⟩ := hrat γ
    have e3 : (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)).rho (Formalism.L2.Col.ratHom X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) γ) v =
        rhoV X.B.fields.emb X.B.wts.sgTrue γ.1 v :=
      congrArg (fun g => rhoV X.B.fields.emb X.B.wts.sgTrue g v) (LiftPres.ufGL_ratHom X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) γ)
    have e4 := (congrArg c e3).trans (hint (eΓ γ) γE γ.1 hr hm v)
    exact congrArg₂ (fun (a : ℂ) (w : cX.W) => a • w) (hchar k) e4
  let P0 := colClassPres (F := ↥X.toD7.host.F) (E := X.toD7.host.E) (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) hS
      (Formalism.L2.Col.mtildeKOk (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 hX) X.B.embLL
      (cX.coef.ρ.comp eΓ.toMonoidHom) χ' coef hli hspan hpair hK1 hgl
  have hq : ∀ x : Formalism.L2.Col.UAd X.toD7.sp.cm (X.B.R.N X.B.R.m - 1),
      colQ (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) x = RowAd.decoAd X I t (e x) := by
    intro x
    refine (Formalism.L2.Col.decoPt_mk (F := ↥X.toD7.host.F) (E := X.toD7.host.E) X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅
      (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) x).trans ?_
    unfold RowAd.decoAd
    rw [he]
    rfl
  have hχ : ∀ (k : colJ X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1)
        ((Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv).grp) (hk : e k ∈ (levEnv X.toD7.sp.X' L.βX (L.datXt t)).J),
      (levEnv X.toD7.sp.X' L.βX (L.datXt t)).χ ⟨e k, hk⟩ = χ' k := fun k hk => rfl
  have hρ : ∀ γ, cX.coef.ρ (eΓ γ) = (cX.coef.ρ.comp eΓ.toMonoidHom) γ := fun _ => rfl
  refine ⟨P0.transport e eΓ hι hρ hJ hχ, fun x => rfl, ?_, ?_⟩
  · intro c'
    exact (hq _).symm.trans ((colAdPts (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) hS).q_y c')
  · intro f h
    have h1 := GlobalTheory.Mem.R3.LiftPres.transport_ext P0 e eΓ hι hρ hJ hχ f (e.symm h)
    rw [MulEquiv.apply_symm_apply] at h1
    refine h1.trans ?_
    refine (GlobalTheory.Mem.R3.LiftPres.classPresOf_ext (colAdPts (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) hS) _ _ _ _ coef hli hspan hpair hK1 hgl f
      (e.symm h)).trans ?_
    have h2 : (colAdPts (hc := X.toD7.sp.cm) (Formalism.L2.Col.rf_onDeco (Formalism.L2.Col.rowVal (Pr := X.B.primes px) X.B.wts (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))
        (Formalism.L2.Col.rowTyKK I.Ch I.sel t.1).inv) hS).q (e.symm h) = RowAd.decoAd X I t h :=
      (hq _).trans (by rw [MulEquiv.apply_symm_apply])
    rw [h2]
    rfl
end GlobalTheory.Mem.R3.RowStdPres
