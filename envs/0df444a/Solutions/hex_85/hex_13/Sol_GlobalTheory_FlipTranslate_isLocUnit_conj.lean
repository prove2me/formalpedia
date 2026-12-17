-- Prove2me | solution 1 for GlobalTheory.FlipTranslate.isLocUnit_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:29.971109+00:00
-- url     : https://prove2.me/submissions/f173bf60-b350-4f48-9085-e22fa53a3ecf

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
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_23.Thm_Formalism_FourierDecayAlt_P_S3x8_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_be.hex_47.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_cA
import Theorems.hex_2a.hex_95.Thm_Formalism_IndefR_Fock_DRho_infPart_cA
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_AdelicLatMove_toEAf_cA
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_DilScalar_int_mul
import Theorems.hex_65.hex_a2.Thm_GlobalTheory_ExportSeries_Model_ct_mul
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_ExportSeries_Model_int_ct
import Theorems.hex_e2.hex_d6.Thm_GlobalTheory_ExportSeries_Model_int_mul
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_90.hex_c4.Thm_GlobalTheory_FlatThreeSteps_idemAt_conj
import Theorems.hex_d5.hex_a2.Thm_GlobalTheory_FlipTranslate_resS_conj
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_Formalism_L2_Col_HostOk_conjK
import Theorems.hex_66.hex_db.Thm_GlobalTheory_FrameRed_int_mul
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_23.Thm_GlobalTheory_IdemIntegral_toEAf_mem_of_finPart
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_LatHalfInt_toEAf_mem_of_finPart
import Theorems.hex_52.hex_71.Thm_GlobalTheory_LengthCommensurable_inf
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_LocWCompare_infPart_cA
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_PhaseReal_infPart_cA
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_PlaceVec_cF_mem_int
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_49.hex_cd.Thm_GlobalTheory_ResConjPlace_resS_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_0c.Thm_GlobalTheory_RowSpan_RowStable_inf
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_SW_RecSum_Near_inf
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_d1.Thm_GlobalTheory_StdFrames_toEAf_cA
import Theorems.hex_41.hex_48.Thm_GlobalTheory_SumHecke_infPart_cA
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_ca.hex_be.Thm_GlobalTheory_VacInert_infPart_cA
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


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
open GlobalTheory.ConjTwist
namespace GlobalTheory.FlipTranslate
theorem _root_.solution {D : D7} {PP : Pl D.host.E} (h : Formalism.L2.NTheta.IsIdemAt (idemAt PP) PP) {u : (kP PP)ˣ} {x : (AE D)ˣ}
    (hx : IsLocUnit PP u x) :
    IsLocUnit (conjPl PP) (Units.map (conjK PP).toMonoidHom u) (Units.map (cA D).toMonoidHom x) := by
  have hi : ∀ z : AE D, finPart D z ∈ intAE D → finPart D (cA D z) ∈ intAE D := fun z hz =>
    GlobalTheory.PlaceDatum.finPart_mem_of_toEAf (by
      rw [GlobalTheory.AdelicLatMove.toEAf_cA]; exact GlobalTheory.PlaceVec.cF_mem_int (GlobalTheory.IdemRes.toEAf_mem_of_finPart hz))
  refine ⟨?_, ?_, hi _ hx.int, hi _ hx.int', ?_⟩
  · have := congrArg (cA D) hx.off
    rw [map_mul, map_sub, map_one] at this
    rw [GlobalTheory.FlatThreeSteps.idemAt_conj h]
    exact this
  · have h0 : infPart D ((x : AE D) - 1) = 0 := by rw [map_sub, hx.inf, map_one, sub_self]
    have h1 := GlobalTheory.PlaceVec.infPart_cA h0
    rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h1
    exact h1
  · obtain ⟨k1, k2⟩ := hx.res
    refine ⟨GlobalTheory.IdemRes.toEAf_mem_of_finPart (hi _ hx.int), ?_⟩
    rw [resS_conj PP ⟨_, k1⟩ _ (GlobalTheory.AdelicLatMove.toEAf_cA _), k2]
    rfl
end GlobalTheory.FlipTranslate
