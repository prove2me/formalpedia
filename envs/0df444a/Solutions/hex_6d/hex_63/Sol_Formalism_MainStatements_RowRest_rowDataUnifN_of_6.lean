-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.rowDataUnifN_of_6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:48:10.598928+00:00
-- url     : https://prove2.me/submissions/d52254aa-9b47-4968-aab3-7e7520b10993

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChainG
import Definitions.hex_27.hex_90.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_StepThmBPinnedCOfN
import Theorems.hex_28.hex_9e.Thm_Formalism_MainStatements_RowRest_goodW_all
import Theorems.hex_e3.hex_5c.Thm_Formalism_MainStatements_RowRest_goodS_deg
import Theorems.hex_6f.hex_a1.Thm_Formalism_FourierDecayAlt_P_Dx3_integrand_aesm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_f4.hex_63.Thm_Formalism_L2_SG_Pf_LocJEq_integrand_aesm
import Theorems.hex_e0.hex_8c.Thm_Formalism_L2_SG_Pf_LocNorm_locNormPK_of
import Theorems.hex_0b.hex_c1.Thm_Formalism_L2_SG_Pf_OOCore3_jFactPK_of_core
import Theorems.hex_80.hex_c5.Thm_Formalism_L2_SG_Pf_OOCore3_localAmplitudesPositive_of_kernel
import Theorems.hex_c3.hex_60.Thm_Formalism_L2_SG_Pf_OOCore3_ooCorePK_of
import Theorems.hex_bf.hex_47.Thm_Formalism_L2_SG_Pf_OOCore3_thetaWinP_of_K
import Theorems.hex_d2.hex_78.Thm_Formalism_L2_SG_Pf_RMeasP_rMeasExP_of_goodW
import Theorems.hex_55.hex_6b.Thm_Formalism_L2_SG_Pf_choiceExists
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_ba.hex_d2.Thm_Formalism_L2_SG_Pf_wuBesselOfLoc_all
import Theorems.hex_61.hex_7e.Thm_Formalism_L2_SG_ThmSOwn_gap_hypothesis_of_hypotheses
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_integrand_aesm
import Theorems.hex_d3.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_integrand_aesm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.BDat Formalism.L2.SG.ThmBUseR
  Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDatR Formalism.L2.SG.Pf.GoodS Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainStatements.RowRest
theorem _root_.solution (hBW : BesselOfW) (hR : ThmBChain6.AmplitudeBoundsAllChoicesUniform) : RowDataUnifN := by
  intro Cg cb Cw cT CT C0
  obtain ⟨C1, Cn, a, b, h2⟩ := hR Cg cb Cw cT CT C0
  refine ⟨C1, Cn, max a 29, max b 16, fun C' Cl h1 h3 D large₂ X Y u u' hc hb X0 ψ hBT sd C Th F0 what₂ vR Q i0 i0' νq
    Irat Ire hO ν hp => ?_⟩
  have hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D :=
    Formalism.L2.SG.ThmSOwn.gap_hypothesis_of_hypotheses hc.1.1 (le_trans (le_max_right _ _) h3) (le_trans (le_max_right _ _) h1)
  obtain ⟨hIre, θ, hθ, hw, hrest⟩ := h2 C' Cl (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h3) D large₂ X Y u u'
    hc hb X0 ψ hBT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hO ν hp
  haveI : Nonempty D.what₂.Word := ⟨u⟩
  obtain ⟨Cc⟩ := choiceExists X θ hθ
  have hLF := LocF.locFactor_holds hG Cc
  have hB : WuBessel Cc := wuBesselOfLoc_all Cc hG hBW hLF (fun τ => dsTr Cc τ) (fun τ => haarTr Cc τ)
    (fun u τ => colsTypeTr Cc u τ)
  obtain ⟨⟨νl, hQ, hU⟩, hK, hWK, hN⟩ := hrest Cc hB
  have hJ := OOCore3.jFactPK_of_core Y u u' ν Cc hB large₂ C1 (OOCore3.ooCorePK_of Y u u' ν Cc hB large₂ C1 νl hQ
    (LocNorm.locNormPK_of Y u u' Cc hB large₂ C1 νl hU (fun w τ => LocJEq.integrand_aesm Cc hB u u' τ _ _) hK hWK))
  choose dg hdg using goodS_deg hLF hB u u'
  exact ⟨hIre, θ, Cc, hB, hθ, hw, ⟨dg, hdg⟩, RMeasP.rMeasExP_of_goodW Cc u u' (goodW_all Cc u u'),
    OOCore3.localAmplitudesPositive_of_kernel Y u u' ν Cc hB large₂ C1 hJ, OOCore3.thetaWinP_of_K Y u u' ν Cc hB large₂ C1 hJ, hN⟩
end Formalism.MainStatements.RowRest
