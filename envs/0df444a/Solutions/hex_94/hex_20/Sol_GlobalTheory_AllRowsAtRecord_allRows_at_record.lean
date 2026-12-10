-- Prove2me | solution 1 for GlobalTheory.AllRowsAtRecord.allRows_at_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:47:37.750689+00:00
-- url     : https://prove2.me/submissions/926e4b9f-63e1-4916-899e-40f288ff5ba2

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_7d.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsClosed
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsCountBase
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_e0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AllRowsAtRecord
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_AllRowsAtRecord_stdChar_ne
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_AllRowsAtRecord_countAllRows_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_68.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_f
import Theorems.hex_9b.hex_30.Thm_Formalism_L2_SG_AllRowsOf_thirdTie_allRows
import Theorems.hex_c9.hex_38.Thm_Formalism_L2_SG_AllRowsOf_tieCountAt_allRowsOf
import Theorems.hex_7d.hex_53.Thm_Formalism_L2_SG_Pf_AllRowsClosed_etAlg_holds
import Theorems.hex_54.hex_b2.Thm_Formalism_L2_SG_Pf_AllRowsClosed_etUnip_holds
import Theorems.hex_98.hex_e2.Thm_Formalism_L2_SG_Pf_AllRowsCountBase_countBase_of
import Theorems.hex_0c.hex_a9.Thm_Formalism_L2_SG_Pf_AllRowsCountBase_hc_X
import Theorems.hex_86.hex_28.Thm_Formalism_L2_SG_Pf_AllRowsCountBase_splits_X
import Theorems.hex_00.hex_0c.Thm_Formalism_L2_SG_Pf_AllRowsLab_rowsLab_holds
import Theorems.hex_90.hex_db.Thm_Formalism_L2_SG_Pf_AllRowsPCount_pCountTie_holds
import Theorems.hex_02.hex_89.Thm_Formalism_L2_SG_Pf_AllRowsRedKer_redKerP_holds
import Theorems.hex_69.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_one_le_f
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2d.hex_a5.Thm_Formalism_MainNotions_N_CylinderCountFamily_countCylAt_of
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.AllJoin Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
noncomputable section
open GlobalTheory GlobalTheory.AllRowsAtRecord
open Formalism.L2.SG.AllRowsOf
namespace GlobalTheory.AllRowsAtRecord
theorem _root_.solution : Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (G : GoodOp X)
    (ι : D.s.HH ≃ₗᵢ[ℂ] HHX X) (n₀ : ℕ) (Alev C₃ c₃ cb c : ℝ), 0 < c → c ≤ c₃ → Formalism.L2.SG.ConcreteSettingExists.GapHyp D →
    AutTie D X.B X.pl → RowDictTie X G ι → GlobalTheory.LabPin.LabTie X ι → (∀ P, CountE.CountIdempotentsClass P D n₀ Alev C₃ c₃ cb) →
    AdmissibleBoundsFromSource.CountTheoremHypotheses D large₂ n₀ Alev C₃ cb → 4 * D.R.r < D.host.g 1 →
    ∃ A : AllRows D, LabelCountGoodInjective A ∧ AllJoinA A ∧ CountAllRows A (epsC c D.R.r D.R.f) := by
  intro hRF D large₂ X G ι n₀ Alev C₃ c₃ cb c hc hcc hG hAut hT hLab hCnt hp hg1
  have hL : RowsLab X := Formalism.L2.SG.Pf.AllRowsLab.rowsLab_holds X hRF hG G ι hT hLab hAut
  have hψ : ∀ k, stdChar D k ≠ 1 := stdChar_ne D
  have hB : CountBase X n₀ Alev C₃ cb := Formalism.L2.SG.Pf.AllRowsCountBase.countBase_of X hAut hp hg1
  refine ⟨Formalism.L2.SG.Pf.AllRowsClosed.allRowsOfL X (stdChar D) hψ hL, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact thirdTie_allRows (hI := etInt_holds X)
  · refine ⟨⟨X.pl, hAut⟩, fun v => Formalism.L2.SG.Pf.AllRowsCountBase.hc_X X hAut v, fun _ => ?_⟩
    change Formalism.MainNotions.S.SplitsCompl X.B.I.E X.B.g₀
    rw [X.g0_eq]
    exact Formalism.L2.SG.Pf.AllRowsCountBase.splits_X X 0
  · exact ⟨stdChar D, hψ, fun _ _ => rfl⟩
  · have hN : 2 ≤ D.R.r := le_trans (by norm_num) hG.1
    have hf : 1 ≤ D.R.f := by exact_mod_cast Formalism.MainNotions.S.one_le_f (D := D)
    have hTC := tieCountAt_allRowsOf (X := X) (ψ₀ := stdChar D) (hJ := ejIdem_holds D (stdChar D))
      (hU := etUniv_of X (redKer_of X (redKerOne_of X (Formalism.L2.SG.Pf.AllRowsRedKer.redKerP_holds X 0)
        (Formalism.L2.SG.Pf.AllRowsRedKer.redKerP_holds X 1))))
      (hO := Formalism.L2.SG.Pf.AllRowsClosed.etOne_holds X (stdChar D) hψ) (hI := etInt_holds X) (hL := hL) hB
      (fun _ _ => Formalism.L2.SG.Pf.AllRowsClosed.etAlg_holds X _)
      (fun k S => Formalism.L2.SG.Pf.AllRowsClosed.etUnip_holds X k S)
    have hC : Formalism.MainNotions.N.CylinderCountFamily.CountCylAt D (Formalism.L2.SG.Pf.AllRowsClosed.allRowsOfL X (stdChar D) hψ hL).toAt c₃ :=
      Formalism.MainNotions.N.CylinderCountFamily.countCylAt_of D _ (hCnt Formalism.MainNotions.S.CountE.PCount) hTC
        (Formalism.L2.SG.Pf.AllRowsPCount.pCountTie_holds X (stdChar D) hψ hL)
    obtain ⟨-, -, -, -, -, -, -, hpos⟩ := hB
    exact countAllRows_of _ hc hcc hN hf hC hpos
end GlobalTheory.AllRowsAtRecord
