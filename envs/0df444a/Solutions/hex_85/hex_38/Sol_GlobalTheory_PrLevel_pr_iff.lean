-- Prove2me | solution 1 for GlobalTheory.PrLevel.pr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:35:16.748218+00:00
-- url     : https://prove2.me/submissions/0f0c1b2e-2cbc-4c8a-8e13-5fd9bb12161d

import Mathlib
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowGrpEq
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEq
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiUnipotentEqProdRootExchange
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacesPartMovedLevelKeepsStandardHomLattice
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemFlagUnipotentRadicalOfBesselNormalFrameLocal
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_90.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFlagNOfBlocks
import Definitions.hex_cf.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumePeriodProjectionSetEqFamilyLevel
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_PrLevel_phi_emb
import Theorems.hex_09.hex_27.Thm_GlobalTheory_PrLevel_phi_mem
import Theorems.hex_c3.hex_40.Thm_GlobalTheory_PrLevel_phi_diag
import Theorems.hex_2a.hex_f2.Thm_GlobalTheory_PrLevel_mem_of_phi
import Theorems.hex_da.hex_e2.Thm_GlobalTheory_PrLevel_inBasis_off
import Theorems.hex_b3.hex_48.Thm_GlobalTheory_PrLevel_KO_frame
import Theorems.hex_a5.hex_82.Thm_GlobalTheory_PrLevel_diag_mul
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_PrLevel_mem_conj_KO
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_70.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr10_diag_mul
import Theorems.hex_d3.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr8_diag_mul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_69.hex_bb.Thm_Formalism_FourierDecayAlt_P_K_diag_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b4.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_phi_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_3e.hex_5b.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_phi_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5a.hex_94.Thm_GlobalTheory_AdjointPair_infPart_cA
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_58.hex_4e.Thm_GlobalTheory_FunObj_LevRowSucc_prodLev_inf_UA
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_LocWCompare_infPart_cA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_92.hex_f9.Thm_GlobalTheory_OffPartLattice_cpt_idemSum
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_73.hex_d3.Thm_GlobalTheory_PrLevel_KO_of_mul
import Theorems.hex_ef.hex_b1.Thm_GlobalTheory_PrLevel_diag_props
import Theorems.hex_e9.hex_f4.Thm_GlobalTheory_PrLevel_embX_KO
import Theorems.hex_05.hex_cb.Thm_GlobalTheory_PrLevel_frameGL_KO
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_df.Thm_GlobalTheory_RowRep_exists_inBasis_eq
import Theorems.hex_6b.hex_32.Thm_GlobalTheory_RowRep_exists_suppAt_loc_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ca.hex_be.Thm_GlobalTheory_VacInert_infPart_cA
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_WeilProduct_mem_GfC_of_supp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2e.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_diag_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_53.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_phi_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped NNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.PrLevel
open GlobalTheory.RootEx GlobalTheory.RowRep GlobalTheory.SplitWeil GlobalTheory.FunObj.LevRowSucc
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.PrLevel
theorem _root_.solution {A B : HSp D} {c : ℕ} {ε : D.host.E} {d : HermitianOrthogonalExtensionData A B c ε} {N : Subgroup (GA D B)} {em : GA D A →* GA D B}
    (hS : Shape d N em) (hc : 1 ≤ c) {Λ : Submodule (𝓞 D.host.E) (Fin B.rank → D.host.E)} {β : GL (Fin A.rank) (Lev.EAf D)}
    {β' β'' : GL (Fin B.rank) (Lev.EAf D)} (hβ' : IsFrame β' Λ) (hβ'' : IsFrame β'' Λ) (hsd : IsSelfDualC B Λ)
    {e : AE D} {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) {u : ∀ w : P, Fin c → Kw w.1}
    (hF : ∀ w : P, IsSumFrame d w.1 β β' (u w)) (hF' : ∀ w, ∃ u, IsSumFrame d w β β'' u) {a b : P → ℕ}
    (ha : ∀ w, a w = A.rank) (hb : ∀ w, b w = B.rank) (hab : ∀ w, a w + c = b w) {δ r x : GA D B} {l : Fin c → D.host.E}
    (h0 : HMul.hMul (mt B δ) (rat (frameMat B A d.ι)) = rat (frameMat B A d.ι))
    (h1 : HMul.hMul (mt B δ) (rat d.a) = rat (d.a * diagonal l)) (hr : SuppAt e B r) (s ρ : ∀ w : P, GL (Fin (b w)) (Kw w.1))
    (hs : ∀ w, ∃ f, (frameGL (hab w) (s w)).val = diagonal f ∧ ∀ i, f (.inl i) = 1)
    (hloc : ∀ w : P, inBasis (hb w) β' w.1 (Lev.finE B r) = s w * ρ w) (hx : x ∈ GfC B)
    (hfin : Lev.finE B x = Lev.finE B (δ * r)) {g : GA D A} (hg : g ∈ GfC A) :
    (∃ n ∈ N, x⁻¹ * (n * em g) * x ∈ GfC B ⊓ (congLev D.sp.cm B.gram Λ ⊤).comap (Lev.finE B)) ↔
      Lev.finE A g ∈ prodLev β P ha fun w =>
        symPr (((KO (Kw w.1) (Fin (b w))).map (MulAut.conj (ρ w)).toMonoidHom).map (frameGL (hab w)).toMonoidHom) := by
  have k1 := prodLev_inf_UA hβ' hsd P hb (fun w => KO (Kw w.1) _) fun _ => rfl
  have k2 := prodLev_inf_UA hβ'' hsd P (n' := fun _ => B.rank) (fun _ => rfl) (fun w => KO (Kw w.1) _) fun _ => rfl
  obtain ⟨Y, hY⟩ : ∃ Y : ∀ w : P, GL (Fin (a w) ⊕ Fin c) (Kw w.1), ∀ w, Y w = phi (hb w) (hab w) β' w.1 δ * frameGL (hab w) (s w) :=
    ⟨_, fun _ => rfl⟩
  have hYp : ∀ w : P, (∀ u ∈ symN (Kw w.1) (Fin (a w)) c, (Y w)⁻¹ * u * Y w ∈ symN (Kw w.1) (Fin (a w)) c) ∧
      (∀ u ∈ symN (Kw w.1) (Fin (a w)) c, Y w * u * (Y w)⁻¹ ∈ symN (Kw w.1) (Fin (a w)) c) ∧
      ∀ g, Y w * embX c g = embX c g * Y w := fun w => by
    obtain ⟨f, hf, hf'⟩ := diag_mul (phi_diag (hF w) (ha w) (hb w) (hab w) h0 h1) (hs w)
    exact diag_props (hY w ▸ hf) hf'
  have px : ∀ w : P, phi (hb w) (hab w) β' w.1 x = Y w * frameGL (hab w) (ρ w) := fun w => by
    have e1 : phi (hb w) (hab w) β' w.1 x = phi (hb w) (hab w) β' w.1 (δ * r) :=
      congrArg (fun z => frameGL (hab w) (inBasis (hb w) β' w.1 z)) hfin
    have e2 : phi (hb w) (hab w) β' w.1 r = frameGL (hab w) (s w * ρ w) := congrArg (frameGL (hab w)) (hloc w)
    rw [e1, map_mul, e2, map_mul, hY, mul_assoc]
  have qx : ∀ w : Pl D.host.E, (∀ v ∈ P, w.under (𝓞 D.host.F) ≠ v.under (𝓞 D.host.F)) →
      phi rfl d.rank β'' w x = phi rfl d.rank β'' w δ := fun w hw => by
    have e1 : phi rfl d.rank β'' w x = phi rfl d.rank β'' w (δ * r) :=
      congrArg (fun z => frameGL d.rank (inBasis rfl β'' w z)) hfin
    have e2 : phi rfl d.rank β'' w r = frameGL d.rank 1 := congrArg (frameGL d.rank) (inBasis_off he hr β'' hw)
    rw [e1, map_mul, e2, map_one, mul_one]
  have qp : ∀ w : Pl D.host.E,
      (∀ u ∈ symN (Kw w) (Fin A.rank) c, (phi rfl d.rank β'' w δ)⁻¹ * u * phi rfl d.rank β'' w δ ∈ symN (Kw w) (Fin A.rank) c) ∧
      ∀ g, phi rfl d.rank β'' w δ * embX c g = embX c g * phi rfl d.rank β'' w δ := fun w => by
    obtain ⟨v, hv⟩ := hF' w
    obtain ⟨f, hf, hf'⟩ := phi_diag hv rfl rfl d.rank h0 h1
    exact ⟨(diag_props hf hf').1, (diag_props hf hf').2.2⟩
  have alg : ∀ {G : Type} [Group G] (y n z : G), y * z = z * y → y⁻¹ * (n * z) * y = y⁻¹ * n * y * z := fun y n z h => by
    rw [mul_assoc _ y z, h]; group
  constructor
  · rintro ⟨n, hn, -, hk⟩
    replace hk : Lev.finE B (x⁻¹ * (n * em g) * x) ∈ congLev D.sp.cm B.gram Λ ⊤ := hk
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun w => ?_, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => ?_⟩
    · have h2 := (frameGL_KO (hab w) _).2
        (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (k1 ▸ hk)).1).1 w))
      replace h2 : phi (hb w) (hab w) β' w.1 (x⁻¹ * (n * em g) * x) ∈ KO (Kw w.1) _ := h2
      rw [map_mul, map_mul, map_mul, map_inv, px, phi_emb hS (hF w) (ha w)] at h2
      refine ⟨_, (hYp w).1 _ (phi_mem hS hc (hF w) (ha w) (hb w) (hab w) hn), (mem_conj_KO _ _ _).2 ?_⟩
      rw [← alg _ _ _ ((hYp w).2.2 _)]
      convert h2 using 1
      group
    · have h2 := (frameGL_KO d.rank _).2 (Subgroup.mem_comap.1
        (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (k2 ▸ hk)).1).2 w) hw))
      replace h2 : phi rfl d.rank β'' w (x⁻¹ * (n * em g) * x) ∈ KO (Kw w) _ := h2
      obtain ⟨v, hv⟩ := hF' w
      rw [map_mul, map_mul, map_mul, map_inv, qx w hw, phi_emb hS hv rfl, alg _ _ _ ((qp w).2 _)] at h2
      exact KO_of_mul hc ((qp w).1 _ (phi_mem hS hc hv rfl rfl d.rank hn)) h2
  · intro h
    obtain ⟨hP, hO⟩ := Subgroup.mem_inf.1 h
    choose v hv hv' using fun w : P => Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hP w)
    choose z hz using fun w : P => exists_inBasis_eq (hb w) β' w.1 ((frameGL (hab w)).symm (Y w * v w * (Y w)⁻¹))
    obtain ⟨n, hns, hn⟩ := exists_suppAt_loc_eq B P e he z
    have pn : ∀ w : P, phi (hb w) (hab w) β' w.1 n = Y w * v w * (Y w)⁻¹ := fun w =>
      (congrArg (frameGL (hab w)) (hz w _ (hn w))).trans ((frameGL (hab w)).apply_symm_apply _)
    have e0 : infPart D (e + cA D e) = 0 := by
      rw [RingHom.map_add, (GlobalTheory.FunObj.Comparison₂.cpt_idemSum he).1, GlobalTheory.PlaceDatum.infPart_cA (GlobalTheory.FunObj.Comparison₂.cpt_idemSum he).1, add_zero]
    refine ⟨n, mem_of_phi hS hc he hF ha hb hab hns fun w => pn w ▸ (hYp w).2.1 _ (hv w),
      Subgroup.mem_inf.2 ⟨(GfC B).mul_mem ((GfC B).mul_mem ((GfC B).inv_mem hx)
        ((GfC B).mul_mem (GlobalTheory.WeilProduct.mem_GfC_of_supp e0 hns) (hS.2.2 g hg))) hx, ?_⟩⟩
    change Lev.finE B (x⁻¹ * (n * em g) * x) ∈ congLev D.sp.cm B.gram Λ ⊤
    rw [← k1]
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun w => ?_,
      Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => ?_⟩, GlobalTheory.LevSplit.finE_mem_UA _ _⟩
    · refine Subgroup.mem_comap.2 ((frameGL_KO (hab w) _).1 ?_)
      change phi (hb w) (hab w) β' w.1 (x⁻¹ * (n * em g) * x) ∈ KO (Kw w.1) _
      rw [map_mul, map_mul, map_mul, map_inv, px, phi_emb hS (hF w) (ha w), pn]
      have h2 := (mem_conj_KO _ _ _).1 (hv' w)
      convert h2 using 1
      rw [_root_.mul_inv_rev, mul_assoc (frameGL (hab w) (ρ w))⁻¹, mul_assoc (frameGL (hab w) (ρ w))⁻¹,
        ← mul_assoc _ (Y w) (frameGL (hab w) (ρ w)), alg _ _ _ ((hYp w).2.2 _)]
      group
    · refine Subgroup.mem_comap.2 (KO_frame hβ' hβ'' w ((frameGL_KO d.rank _).1 ?_))
      change phi rfl d.rank β'' w (x⁻¹ * (n * em g) * x) ∈ KO (Kw w) _
      obtain ⟨v, hv⟩ := hF' w
      have e2 : phi rfl d.rank β'' w n = frameGL d.rank 1 := congrArg (frameGL d.rank) (inBasis_off he hns β'' hw)
      rw [map_mul, map_mul, map_mul, map_inv, qx w hw, phi_emb hS hv rfl, alg _ _ _ ((qp w).2 _), e2, map_one, mul_one,
        inv_mul_cancel, one_mul]
      exact embX_KO (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hO w) hw))
end GlobalTheory.PrLevel
