-- Prove2me | solution 1 for GlobalTheory.CountConst.countConst_eq_unscaledConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:48:13.089314+00:00
-- url     : https://prove2.me/submissions/acecf2f6-3eb2-4374-88fc-e984e63865ac

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_0a.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcAllC
import Definitions.hex_a8.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AutLzNonempty
import Definitions.hex_d7.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SummableLogAlpD
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Definitions.hex_1e.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_RealBracketOfRowBlock
import Definitions.hex_83.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvHoldsGen
import Definitions.hex_96.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolUD
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_7f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsSumCPf
import Definitions.hex_0d.hex_c1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocFramePrim
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_3c.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Rescale
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Definitions.hex_7d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
import Definitions.hex_15.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountConstantEqUnscaledMainConstant
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_6b.hex_55.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_Q0
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f1.hex_09.Thm_Formalism_HermitianLatticeCounting_Final_S6_n0c
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_76.hex_3a.Thm_Formalism_L2_SG_Closed_CovolRef_outright
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_2f.hex_14.Thm_Formalism_L2_SG_LocVol_locTieX_of
import Theorems.hex_f1.hex_d3.Thm_Formalism_L2_SG_MassDataConc_RhoTieC_closed
import Theorems.hex_3a.hex_01.Thm_Formalism_L2_SG_NGAnalytic_MassDataLemmas_kapN_pos
import Theorems.hex_96.hex_e9.Thm_Formalism_L2_SG_PairVal_massRows_pos
import Theorems.hex_c0.hex_6f.Thm_Formalism_L2_SG_Pf_AlTie_etaTie_of
import Theorems.hex_ab.hex_65.Thm_Formalism_L2_SG_Pf_AlTie_locOf_al_eq
import Theorems.hex_fa.hex_e1.Thm_Formalism_L2_SG_Pf_LocVolPrim_primX
import Theorems.hex_da.hex_eb.Thm_Formalism_L2_SG_Pf_MassDataPos_quotVolPosC_of
import Theorems.hex_74.hex_9b.Thm_Formalism_L2_SG_Pf_NcAllC_ncTieC_of_closed
import Theorems.hex_f6.hex_63.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConv_holds_gen
import Theorems.hex_46.hex_31.Thm_Formalism_L2_SG_Pf_Rescale_frame_stdX
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_Pf_Rescale_standard_gram_nondegenerate
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_73.hex_fd.Thm_Formalism_L2_SG_Pf_ngFac_pos
import Theorems.hex_fb.hex_a6.Thm_Formalism_L2_SG_Pf_typFacts_holds
import Theorems.hex_27.hex_11.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_tprod_alpD_pos
import Theorems.hex_26.hex_95.Thm_Formalism_L2_SG_RhoPf_massRows_pos
import Theorems.hex_68.hex_5b.Thm_Formalism_L2_SG_WConst_kapN_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_f7.hex_ce.Thm_MassDataVolumesW_stepCM
import Theorems.hex_b1.hex_a5.Thm_MassDataVolumesW_stepHerm
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_83.hex_84.Thm_PI_OmFibreUniq_W_SdCore_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_a1.hex_68.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_eU
import Theorems.hex_ef.hex_1f.Thm_locFramePrim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CountConst
set_option maxHeartbeats 4000000
namespace GlobalTheory.CountConst
theorem _root_.solution : PI.VolStabS.MassDataS.SWXS → ∀ (Cg cb Cw cT CT C0 C' Cl : ℝ) (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' → 2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k → (D.mem u).A.T ≡ (D.mem u').A.T [MOD (gS D) ^ 2] → ∀ (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ), MassDataTie X hb X0 ψ → ∀ (sd C Th : ℝ) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf), 0 < Formalism.L2.SG.MassDataConc.ngFac D ∧ Formalism.L2.SG.Pf.Cnt.cExpl D (X.Fu u) (Y.what₂ u) * Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u) * ∏' p, Formalism.L2.SG.DataInst.alpD u u' p = (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).AA * Formalism.L2.SG.MassDataConc.ngFac D := by
  intro hSW Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hk hcong hb X0 ψ hT sd C Th F0 what₂ vR Q i0 i0' νq
  obtain ⟨hMT, hI, hS, hMC, hLC, hLT, hdet⟩ := hT
  set Q0 := emptyPairs u u' (X.Fu u) (Y.what₂ u) with hQ0
  set vR0 : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℝ := fun _ => 0 with hvR0
  have hK2 := Formalism.L2.SG.Closed.level_subgroup_properties X
  have hV : 0 < X.volK2 := ENNReal.toReal_pos (ne_of_gt hK2.2.2.1) (ne_of_lt hK2.2.2.2)
  have hH : Formalism.L2.SG.TypedSets.HypX X hb (Y.FN u) (Y.FN u') u u' := ⟨hMT, hK2, Y.FN_fund u, Y.FN_fund u'⟩
  have hStd : Formalism.L2.SG.LocVol.StdHyp X.B.I.cm.sig X.B.I.J ψ :=
    ⟨MassDataVolumesW.stepCM X, MassDataVolumesW.stepHerm X, hI, hS⟩
  have hlat : ∃ L : Submodule (NumberField.RingOfIntegers X.B.I.E) (Fin X.B.I.n → X.B.I.E),
      Submodule.IsLattice X.B.I.E L ∧
      (L : Set (Fin X.B.I.n → X.B.I.E)) = (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    ⟨X.B.I.L, ⟨X.B.I.L_fg, X.B.I.L_span⟩, rfl⟩
  have hdet' : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.gramE X.B.I.cm.sig X.B.I.J
      (Formalism.L2.SG.Sub.tupH (Formalism.L2.SG.TypedSets.frameOf X u'))).det ≠ 0 :=
    Formalism.L2.SG.Pf.Rescale.standard_gram_nondegenerate X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J _ _ _
      (fun x => star_star x) hStd.2.1 (Formalism.L2.SG.Pf.Rescale.frame_stdX X u')
  have hPC := Formalism.L2.SG.Pf.ProdConvCut2.prodConv_holds_gen X hb ψ hI hS hLC u u'
  have hL := Formalism.L2.SG.LocVol.locTieX_of X ψ u (hLC u) (Formalism.L2.SG.Pf.LocVolPrim.primX X u locFramePrim)
  have hL' := Formalism.L2.SG.LocVol.locTieX_of X ψ u' (hLC u') (Formalism.L2.SG.Pf.LocVolPrim.primX X u' locFramePrim)
  have hTF := Formalism.L2.SG.Pf.typFacts_holds X hb u u'
  have hQ := Formalism.L2.SG.Pf.MassDataPos.quotVolPosC_of X hb Y u u' X0 ψ (Y.tO u u') 0 0 1 vR0 Q0 Y.M Y.δ i0 i0' νq hK2 hV
  have hN := Formalism.L2.SG.Pf.NcAllC.ncTieC_of_closed X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') 0 0 1 vR0 Q0
    Y.M Y.δ i0 i0' νq Formalism.L2.SG.Closed.CovolRef_outright hSW hH hMC hStd hlat hdet' hdet hPC hL hL' hTF hQ le_rfl le_rfl
    one_pos hcong (Y.rowsOK u)
  have hρ := Formalism.L2.SG.MassDataConc.RhoTieC_closed X hb Y u u' X0 ψ 0 0 1 vR0 Q0 Y.M Y.δ i0 i0' νq
  have hal := Formalism.L2.SG.Pf.AlTie.locOf_al_eq X (Formalism.L2.SG.Pf.AlTie.etaTie_of X hLT) hk u u' ψ
  have hκ := Formalism.L2.SG.WConst.kapN_pos (D := D)
  have hng := Formalism.L2.SG.Pf.ngFac_pos D
  have hρp := Formalism.L2.SG.RhoPf.massRows_pos X Y u
  have hαp := Formalism.L2.SG.PoincareAmplitudeLowerBounds.tprod_alpD_pos D hk u u'
  refine ⟨hng, ?_⟩
  set B0 := Formalism.L2.SG.MassDataConc.bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') 0 0 1 vR0 Q0 Y.M Y.δ i0 i0' νq
    with hB0
  have eU : kapU D = Formalism.L2.SG.MassDataConc.kapN D := if_pos hκ
  have eA : (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).AA = B0.AA / kapU D := by
    show B0.volB * (B0.Coo / kapU D) * (B0.MM / B0.volZZ) / B0.μK =
      B0.volB * B0.Coo * (B0.MM / B0.volZZ) / B0.μK / kapU D
    ring
  have en : B0.n0c = B0.AA / B0.ρ0 := rfl
  have eal : B0.al = ∏' q, Formalism.L2.SG.DataInst.alpD u u' q := hal
  have eρ : B0.ρ0 = Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u) := hρ
  have key : Formalism.L2.SG.Pf.Cnt.cExpl D (X.Fu u) (Y.what₂ u) =
      B0.n0c * Formalism.L2.SG.MassDataConc.ngFac D / (B0.al * Formalism.L2.SG.MassDataConc.kapN D) := hN
  rw [key, en, eρ, eal, eA, eU]
  field_simp
end GlobalTheory.CountConst
