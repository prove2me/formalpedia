-- Prove2me | solution 1 for GlobalTheory.FlipTranslate.lat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:22.265467+00:00
-- url     : https://prove2.me/submissions/fd727fc2-e7ad-4359-b0ef-d5593d12d994

import Mathlib
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrMulInv
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorThreeStepsConjugatePlaces
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorEqUnitSmulCentralTranslatePlacePart
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnH
import Definitions.hex_18.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInte
import Definitions.hex_a6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeIffUniformiserReductionVanishes
import Definitions.hex_2a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullback
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOFixOfIsThetaAt
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_4d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumLiftDatumSameHalfTranslateConjugatePlac
import Theorems.hex_e8.hex_66.Thm_GlobalTheory_FlipTranslate_ct_ct
import Theorems.hex_37.hex_b3.Thm_GlobalTheory_FlipTranslate_smul_frMapO
import Theorems.hex_0a.hex_eb.Thm_GlobalTheory_FlipTranslate_smul_ct_frMapO
import Theorems.hex_51.hex_a7.Thm_GlobalTheory_FlipTranslate_adj_eq
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_FlipTranslate_fr_eq
import Theorems.hex_40.hex_25.Thm_GlobalTheory_FlipTranslate_frMapO_nsmul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_23.Thm_Formalism_FourierDecayAlt_P_S3x8_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fa.hex_4d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapO_nsmul
import Theorems.hex_78.hex_eb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_actO
import Theorems.hex_98.hex_27.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isHalf_actO
import Theorems.hex_64.hex_a6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isIdemSum_conj
import Theorems.hex_2e.hex_bc.Thm_Formalism_IndefR_Fin_frMapO_nsmul
import Theorems.hex_bb.hex_a7.Thm_Formalism_IndefR_Fin_idemSum_mul_self
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_b3.hex_69.Thm_GlobalTheory_AnUniq_fr_eq
import Theorems.hex_1f.hex_93.Thm_GlobalTheory_AnisoMean_adj_eq
import Theorems.hex_20.hex_cf.Thm_GlobalTheory_ConjLatAdj_mem_latO_of_adj_int
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_ed.hex_89.Thm_GlobalTheory_DilChi_natCast_mem_conjPl
import Theorems.hex_46.hex_d9.Thm_GlobalTheory_DilScalar_idemSum_dil_int
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_DilScalar_int_mul
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_65.hex_a2.Thm_GlobalTheory_ExportSeries_Model_ct_mul
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_ExportSeries_Model_int_ct
import Theorems.hex_e2.hex_d6.Thm_GlobalTheory_ExportSeries_Model_int_mul
import Theorems.hex_02.hex_3a.Thm_GlobalTheory_ExportSeries_idem_eq
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_31.hex_ef.Thm_GlobalTheory_FlatVecSum_ct_ct
import Theorems.hex_45.hex_c3.Thm_GlobalTheory_FlipTranslate_diagW_int
import Theorems.hex_e1.hex_32.Thm_GlobalTheory_FlipTranslate_diagW_mul
import Theorems.hex_a2.hex_78.Thm_GlobalTheory_FlipTranslate_diagW_one
import Theorems.hex_f1.hex_0f.Thm_GlobalTheory_FlipTranslate_gramFr_int
import Theorems.hex_c6.hex_67.Thm_GlobalTheory_FlipTranslate_gramFr_mul_inv
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_66.hex_db.Thm_GlobalTheory_FrameRed_int_mul
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_9d.hex_64.Thm_GlobalTheory_HalfAdjLattice_mem_latO_of_adj_int
import Theorems.hex_b3.hex_14.Thm_GlobalTheory_HalfLatInt_isIntM_adj
import Theorems.hex_60.hex_d5.Thm_GlobalTheory_HalfLatInt_isIntM_of_mem
import Theorems.hex_d5.hex_72.Thm_GlobalTheory_HalfLatInt_mem_of_isIntM
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_9d.hex_e9.Thm_GlobalTheory_HolomorphicArc_nsmul_mem
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_87.hex_23.Thm_GlobalTheory_IdemIntegral_toEAf_mem_of_finPart
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c3.hex_a4.Thm_GlobalTheory_IsoTermMean_adj_eq
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_LatHalfInt_toEAf_mem_of_finPart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_63.hex_9b.Thm_GlobalTheory_Mem_UnipCocompact_idem_eq
import Theorems.hex_b0.hex_93.Thm_GlobalTheory_PhaseReal_adj_eq
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_PlaceVec_cF_mem_int
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_1a.hex_52.Thm_GlobalTheory_QHalfLat_placesOK_of
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_cc.hex_69.Thm_GlobalTheory_Tow_LatHalf_isIntM_adj
import Theorems.hex_ad.hex_be.Thm_GlobalTheory_Tow_LatHalf_isIntM_of_mem
import Theorems.hex_9e.hex_a8.Thm_GlobalTheory_TwistDual_adj_eq
import Theorems.hex_a7.hex_f7.Thm_GlobalTheory_UnipLevi_ct_ct
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
open GlobalTheory GlobalTheory.FlipTranslate
open GlobalTheory.BaseCmp GlobalTheory.OnCmp Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas GlobalTheory.PartFlat
open GlobalTheory.ExportSeries.Model (ct int_mul int_ct ct_mul)
namespace GlobalTheory.FlipTranslate
theorem _root_.solution {D : D7} {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {βS : GL (Fin S.rank) (Datum.EAf D)} {βT : GL (Fin T.rank) (Datum.EAf D)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (fS : Formalism.L2.DIV.IsFrame βS ΛS) (fT : Formalism.L2.DIV.IsFrame βT ΛT)
    {e : AE D} {Q : Finset (Pl D.host.E)} (he : IsIdemSum e Q)
    (hP : ∀ PP ∈ Q, ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    {N : ℕ} (hN : ∀ PP ∈ Q, (N : 𝓞 D.host.E) ∈ PP.asIdeal) {ϖ : 𝓞 D.host.E} (hϖ0 : ϖ ≠ 0)
    (hϖ : ∀ PP ∈ Q, ϖ ∈ PP.asIdeal ∧ ϖ ∉ PP.asIdeal ^ 2) {r : ℕ} {g : GA D S} (hg : IsFlipElt S βS r e (ϖ : D.host.E) g) :
    (∀ w ∈ latAll S T ΛS ΛT, IsHalf e w → actO S T g⁻¹ 1 w ∈ latAll S T ΛS ΛT) ∧
    (∀ w, IsHalf e w → actO S T g⁻¹ 1 w ∈ latAll S T ΛS ΛT → N • w ∈ latAll S T ΛS ΛT) ∧
    (∀ t, IsHalf (cA D e) t → actO S T g⁻¹ 1 t ∈ latAll S T ΛS ΛT → t ∈ latAll S T ΛS ΛT) ∧
    (∀ t ∈ latAll S T ΛS ΛT, IsHalf (cA D e) t → N • actO S T g⁻¹ 1 t ∈ latAll S T ΛS ΛT) := by
  have hϖE : (ϖ : D.host.E) ≠ 0 := by exact_mod_cast hϖ0
  have he' := isIdemSum_conj he
  have hP' : ∀ PP ∈ Q.image conjPl, ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := by
    intro PP hPP
    obtain ⟨P, h, rfl⟩ := Finset.mem_image.1 hPP
    rw [GlobalTheory.DilChi.natCast_mem_conjPl]
    exact hP P h
  obtain ⟨iS, iS'⟩ := gramFr_int hS fS
  obtain ⟨iT, iT'⟩ := gramFr_int hT fT
  have hns : ∀ (c : AE D) (t : WO S T), IsHalf c t → IsHalf c (N • t) := fun c t ht i j => by
    change c * (N • t i j) = N • t i j
    rw [mul_smul_comm, ht i j]
  have hee : e * e = e := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hd : IsIntM (N • toEAf D e • diagW D S.rank r (ϖ : D.host.E)⁻¹) := by
    intro i j
    have k1 : toEAf D e ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
      GlobalTheory.IdemRes.toEAf_mem_of_finPart (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, hee]))
    have k2 := GlobalTheory.IdemRes.toEAf_mem_of_finPart (GlobalTheory.DilScalar.idemSum_dil_int he hN hϖ)
    rw [Matrix.smul_apply, Matrix.smul_apply, diagW, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact nsmul_mem k1 N
    · convert k2 using 1
      rw [map_mul, map_mul, map_mul, map_natCast, map_natCast, nsmul_eq_mul, mul_left_comm]
      rfl
    · rw [mul_zero, smul_zero]; exact zero_mem _
  have hdd : diagW D S.rank r (ϖ : D.host.E)⁻¹ * diagW D S.rank r (ϖ : D.host.E) = 1 := by
    rw [diagW_mul, inv_mul_cancel₀ hϖE, diagW_one]
  have hdd' : diagW D S.rank r (ϖ : D.host.E) * diagW D S.rank r (ϖ : D.host.E)⁻¹ = 1 := mul_eq_one_comm.1 hdd
  refine ⟨fun w hw hh => ?_, fun w hh hw => ?_, fun t hh ht => ?_, fun t ht hh => ?_⟩
  · refine GlobalTheory.HalfLatInt.mem_of_isIntM hS hT fS fT he hP ((isHalf_actO _ _ w).2 hh) ?_
    rw [fr_eq βT hg hh]
    exact int_mul (GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fT he hP hh hw) (int_mul (diagW_int _ _ ϖ) iS)
  · refine GlobalTheory.HalfLatInt.mem_of_isIntM hS hT fS fT he hP (hns _ _ hh) ?_
    have h1 := GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fT he hP ((isHalf_actO _ _ w).2 hh) hw
    have h2 := int_mul (int_mul h1 iS') hd
    rw [fr_eq βT hg hh, Matrix.mul_assoc _ _ (gramFrInv S βS), Matrix.mul_assoc _ _ (gramFrInv S βS), gramFr_mul_inv,
      Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, hdd', Matrix.mul_one, smul_frMapO βS βT hh] at h2
    rwa [frMapO_nsmul]
  · have h1 := GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fT he' hP' ((isHalf_actO _ _ t).2 hh) ht
    have h2 := int_mul (int_mul (diagW_int S.rank r ϖ) (int_ct h1)) iT
    rw [← adj_eq βT hg hh] at h2
    have hid : idem Q = e := idem_eq he
    exact GlobalTheory.ConjLatAdj.mem_latO_of_adj_int hS hT fS fT (GlobalTheory.QHalfLat.placesOK_of he hP) (by rw [hid]; exact hh) h2
  · have hh' := (isHalf_actO g⁻¹ 1 t).2 hh
    refine GlobalTheory.HalfLatInt.mem_of_isIntM hS hT fS fT he' hP' (hns _ _ hh') ?_
    have h1 := GlobalTheory.HalfLatInt.isIntM_adj hS hT fS fT (GlobalTheory.HalfLatInt.isIntM_of_mem hS fS fT he' hP' hh ht)
    have h2 := int_mul (int_mul hd h1) iT'
    rw [adj_eq βT hg hh, Matrix.mul_assoc, Matrix.mul_assoc _ _ (gramFrInv T βT), gramFr_mul_inv, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, hdd, Matrix.one_mul, smul_ct_frMapO βS βT hh'] at h2
    rw [frMapO_nsmul]
    intro i j
    have h3 := GlobalTheory.PlaceVec.cF_mem_int (h2 j i)
    rw [Matrix.smul_apply, map_nsmul] at h3
    rw [Matrix.smul_apply]
    convert h3 using 2
    exact (congrFun (congrFun (ct_ct _) i) j).symm
end GlobalTheory.FlipTranslate
