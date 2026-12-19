-- Prove2me | solution 1 for GlobalTheory.Mem.LiteralAutomorphy.evaluation_grid_of_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:54:11.451419+00:00
-- url     : https://prove2.me/submissions/16915f88-4526-4742-b683-83b71aba1447

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_57.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvLgGGridAOfJoin
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_73.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ExistsWeilDeligneOfLocalInputs
import Definitions.hex_54.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedLinearBound
import Definitions.hex_8e.hex_0c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaPairLiftCuspidalOfHypotheses
import Definitions.hex_bd.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedBaseExistence
import Definitions.hex_a7.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedConstantExistence
import Definitions.hex_5f.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RowSumOfHyp
import Definitions.hex_3e.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedDictionaryEventuallyLarge
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistRatioMemNumberField
import Definitions.hex_52.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomFieldIsNumberField
import Definitions.hex_26.hex_e4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_EvaluationGridOfJoin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1a.hex_5b.Thm_GlobalTheory_DictFree_twisted_dictionary_eventually_large
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_HeckeStrip_completedLBoundedInStrips
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_4b.hex_e7.Thm_GlobalTheory_Mem_LiteralAutomorphy_exGrid_of
import Theorems.hex_c2.hex_bc.Thm_GlobalTheory_Mem_LiteralAutomorphy_exists_weilDeligne_of_localInputs
import Theorems.hex_91.hex_77.Thm_GlobalTheory_Mem_LiteralAutomorphy_gKeyFin
import Theorems.hex_82.hex_04.Thm_GlobalTheory_Mem_LiteralAutomorphy_nfSq_of_fieldDat
import Theorems.hex_43.hex_b6.Thm_GlobalTheory_Mem_LiteralAutomorphy_trSq_holds
import Theorems.hex_2b.hex_46.Thm_GlobalTheory_NFJetProof_nfJet_holds
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_NormSum_inp_all
import Theorems.hex_dc.hex_a5.Thm_GlobalTheory_NormSum_intSt_and_archSt
import Theorems.hex_a4.hex_ac.Thm_GlobalTheory_PairLift_thetaPairLift_cuspidal_of_hypotheses
import Theorems.hex_ca.hex_63.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_abs
import Theorems.hex_d4.hex_5d.Thm_GlobalTheory_RowClaim_rowSum_of_hypotheses_alt
import Theorems.hex_42.hex_e8.Thm_GlobalTheory_RowEx_CarryGrid_carryG
import Theorems.hex_87.hex_c5.Thm_GlobalTheory_RowEx_Carry_flippedTensorsTransferToGrid_proof
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_RowEx_Jet_trJet_of_trFlip
import Theorems.hex_48.hex_a5.Thm_GlobalTheory_RowEx_PhaseCarry_trPhase_of_trFlip
import Theorems.hex_ef.hex_76.Thm_GlobalTheory_RowEx_RatioField_twistRatio_mem_numberField
import Theorems.hex_3e.hex_7c.Thm_GlobalTheory_RowEx_bottomField_isNumberField
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_RowEx_carryS
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_RowEx_carryW_of_weil
import Theorems.hex_d5.hex_09.Thm_GlobalTheory_RowEx_keyFin_holds
import Theorems.hex_0d.hex_e7.Thm_GlobalTheory_RowEx_nfAll_of
import Theorems.hex_a8.hex_f5.Thm_GlobalTheory_RowEx_nfChars
import Theorems.hex_3d.hex_c4.Thm_GlobalTheory_RowEx_nfPhase_of_sumOKK
import Theorems.hex_6a.hex_7d.Thm_GlobalTheory_RowEx_nfRoot
import Theorems.hex_c1.hex_3a.Thm_GlobalTheory_RowEx_trBot_holds
import Theorems.hex_84.hex_f2.Thm_GlobalTheory_RowEx_trEasy
import Theorems.hex_ea.hex_4a.Thm_GlobalTheory_RowEx_twisted_base_existence
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_RowEx_twisted_constant_existence
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_RowEx_twisted_linear_bound
import Theorems.hex_e6.hex_61.Thm_GlobalTheory_SW_KernSum_Tame_abs
import Theorems.hex_1b.hex_42.Thm_GlobalTheory_SqTop_BotSmallProof_botSmall_holds
import Theorems.hex_d5.hex_58.Thm_GlobalTheory_SqTop_fieldDat
import Theorems.hex_47.hex_78.Thm_GlobalTheory_SqTop_lNe_of_functionalEquation
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_ToricTransport_toricRatioConjugates_of_transport
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open GlobalTheory.Mem.Top GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy
namespace GlobalTheory.Mem.LiteralAutomorphy
theorem _root_.solution : GlobalTheory.Published.HoweDualityReal → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.Mem.LiteralAutomorphy.JoinOut → GlobalTheory.Published.HeckeTateFunctionalEquation → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.SquareSt.WeilConvergence → GlobalTheory.SquareSt.LocalMatching → GlobalTheory.SquareSt.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate → ∃ CF0 : ℝ, ∀ CF, CF0 ≤ CF → EvLgG (GridA CF) :=
  fun hw hm P hJ ht K WC LM TA FS =>
    GlobalTheory.Mem.LiteralAutomorphy.evLgG_gridA_of_exGrid
      (GlobalTheory.Mem.LiteralAutomorphy.exGrid_of (_root_.GlobalTheory.Mem.LiteralAutomorphy.exists_weilDeligne_of_localInputs P)
        (isEx_of_separates FS (_root_.GlobalTheory.RowEx.twisted_linear_bound P (_root_.GlobalTheory.PairLift.thetaPairLift_cuspidal_of_hypotheses P)) (_root_.GlobalTheory.RowEx.twisted_base_existence P (_root_.GlobalTheory.RowEx.twisted_constant_existence hw hm P K WC LM TA)))
        (nfAll_of GlobalTheory.RowEx.nfChars nfRoot (GlobalTheory.RowEx.nfPhase_of_sumOKK (_root_.GlobalTheory.RowClaim.rowSum_of_hypotheses_alt P))
          (GlobalTheory.NFJetProof.nfJet_holds (_root_.GlobalTheory.RowClaim.rowSum_of_hypotheses_alt P) GlobalTheory.NormSum.inp_all (_root_.GlobalTheory.DictFree.twisted_dictionary_eventually_large P GlobalTheory.NormSum.inp_all))
          (_root_.GlobalTheory.RowEx.RatioField.twistRatio_mem_numberField P
            (GlobalTheory.ToricTransport.toricRatioConjugates_of_transport
              hJ.2.2.1)
            GlobalTheory.SqTop.fieldDat
            (GlobalTheory.SqTop.lNe_of_functionalEquation (GlobalTheory.Published.HeckeTateFunctionalEquation.abs ht) GlobalTheory.HeckeStrip.completedLBoundedInStrips
              GlobalTheory.SqTop.fieldDat))
          (_root_.GlobalTheory.RowEx.bottomField_isNumberField P GlobalTheory.NormSum.inp_all))
        (GlobalTheory.Mem.LiteralAutomorphy.nfSq_of_fieldDat GlobalTheory.NormSum.intSt_and_archSt.1 GlobalTheory.SqTop.fieldDat
          (GlobalTheory.ToricExist.torEx hJ.2.1 GlobalTheory.SqTop.fieldDat
            (GlobalTheory.SqTop.lNe_of_functionalEquation (GlobalTheory.Published.HeckeTateFunctionalEquation.abs ht) GlobalTheory.HeckeStrip.completedLBoundedInStrips
              GlobalTheory.SqTop.fieldDat))
          GlobalTheory.SqTop.BotSmallProof.botSmall_holds)
        CarryGrid.carryG (GlobalTheory.RowEx.carryW_of_weil P.weilRepresentationUnitaryPair) GlobalTheory.RowEx.carryS trEasy
        (PhaseCarry.trPhase_of_trFlip GlobalTheory.RowEx.Carry.flippedTensorsTransferToGrid_proof) (Jet.trJet_of_trFlip GlobalTheory.RowEx.Carry.flippedTensorsTransferToGrid_proof) GlobalTheory.RowEx.trBot_holds
        GlobalTheory.Mem.LiteralAutomorphy.trSq_holds keyFin_holds GlobalTheory.Mem.LiteralAutomorphy.gKeyFin)
end GlobalTheory.Mem.LiteralAutomorphy
