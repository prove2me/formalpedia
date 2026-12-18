-- Prove2me | solution 1 for GlobalTheory.pairOK_allSites
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:02:51.493563+00:00
-- url     : https://prove2.me/submissions/5efeebb7-e8d8-4461-8047-085d83dbde69

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_59.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerThEntireAlgCoef
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiDetIdAndChiFacAlg
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
import Definitions.hex_a6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedPairDatumDependsOnlyOnReaderLevelStatement
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSiteStatement
import Definitions.hex_4a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarMemAlgebraicClosureStatement
import Definitions.hex_9a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFiniteDataLevelPosBadPrimeFactorsStatement
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeZeroStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeSuccStatement
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteBaseDatumIntegralOffBadPrimesStatement
import Definitions.hex_7f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissible
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero
import Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_76.hex_74.Thm_GlobalTheory_QNormal_IntV_zero
import Theorems.hex_61.hex_e1.Thm_GlobalTheory_SelfDualChiAlg_chi_detId_and_chiFac_alg
import Theorems.hex_f4.hex_5e.Thm_GlobalTheory_T_frame_localLattice_span_kernelLattice_succ
import Theorems.hex_6f.hex_1a.Thm_GlobalTheory_T_frame_localLattice_span_kernelLattice_zero
import Theorems.hex_05.hex_8d.Thm_GlobalTheory_T_intOff_xi0_of_joint
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_T_kernelLattice_selfDual_even_rank_at_site
import Theorems.hex_86.hex_b2.Thm_GlobalTheory_T_latticeTuplePairScalar_mem_algebraicClosure
import Theorems.hex_b6.hex_c2.Thm_GlobalTheory_T_movedPairDatum_congr
import Theorems.hex_9a.hex_d3.Thm_GlobalTheory_T_site_finite_data_level_pos_bad_prime_factors
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_05.hex_65.Thm_GlobalTheory_isUnit_det_frameMatrix_ofCharts
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_kerTh_entire_algCoef
import Theorems.hex_b2.hex_15.Thm_PI_WADVR_Sm_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair) := by
  intro D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X _ std t J S hD
  intro j hj La La' hL hL'
  have hm : (sysS H X std).mm = D.R.m := by
    first | (rfl; done) | exact X.fl_m | exact I.fl_m
  have hjm : j + 1 ≤ D.R.m := hm ▸ hj
  have hSD0 := GlobalTheory.T.kernelLattice_selfDual_even_rank_at_site t std J hD j (by omega) La hL
  have hSD1 := GlobalTheory.T.kernelLattice_selfDual_even_rank_at_site t std J hD (j + 1) hjm La' hL'
  have hA : TaylorLogMetric.admitted D _ _ ((J.fd std).kerN j La) ((J.fd std).kerN (j + 1) La') := ⟨hSD0.1, hSD1.1, hSD0.2, hSD1.2⟩
  have hInt : ∀ x, IntOff (t.O u μ).S (xiM (sysS H X std) (J.fd std) (J.xi0 std S.Xi) j La La' x) :=
    fun x => GlobalTheory.T.intOff_xi0_of_joint t std J S j La La' _
  have hK := GlobalTheory.kerTh_entire_algCoef D t.cc t.δ t.B t.χ t.cc_ok t.δ_ok t.χ_ok (ssRec t u μ) (t.rd u μ).lev _ _ _
    (t.O u μ).S hA (GlobalTheory.T.site_finite_data_level_pos_bad_prime_factors t std J) hInt
  have hC := (GlobalTheory.SelfDualChiAlg.chi_detId_and_chiFac_alg D t.χ t.χ_ok).2 _ _ hA
  have hsp : ∀ (i : ℕ) (hi : i ≤ D.R.m) (Lb : (sysS H X std).Lt i), ((sysS H X std).Pj i).IsLatTup Lb.2 → ∀ v,
      locSp ((sysS H X std).G.P.W v) (J.rho std v) ((J.fd std).kerN i Lb) =
        ((sysS H X std).latAt v i Lb.2).map ((((J.fd std).frM i Lb v).mulVecLin).restrictScalars ((sysS H X std).G.P.W v)) := by
    intro i hi Lb hLb v
    cases i with
    | zero => exact GlobalTheory.T.frame_localLattice_span_kernelLattice_zero t std J hD Lb hLb v
    | succ k => exact GlobalTheory.T.frame_localLattice_span_kernelLattice_succ t std J hD k hi Lb hLb v
  refine ⟨hA, GlobalTheory.T.movedPairDatum_congr t std J S hD j hj La La' hL hL', hK.1, hK.2, GlobalTheory.T.latticeTuplePairScalar_mem_algebraicClosure t std J S hD j hj La La' hL hL',
    hC.1, hC.2, fun v => ⟨?_, ?_, hsp j (by omega) La hL v, hsp (j + 1) hjm La' hL' v⟩⟩
  · exact GlobalTheory.isUnit_det_frameMatrix_ofCharts (J.cp std) J.a ∅ j La v
  · exact GlobalTheory.isUnit_det_frameMatrix_ofCharts (J.cp std) J.a ∅ (j + 1) La' v
end GlobalTheory
