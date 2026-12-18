-- Prove2me | solution 1 for GlobalTheory.T.entry_point_g_at_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:37:00.286372+00:00
-- url     : https://prove2.me/submissions/b590393e-f2e2-45e4-9ffa-c5f8ed09b553

import Mathlib
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParameters
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_ae.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParametersStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_50.hex_07.Thm_GlobalTheory_Fc_RL_at_hDcPtG
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), RL.At (prmR N S Γ) R1.DecompositionConditionAtBundlePoints := by
  first | exact @GlobalTheory.Fc.RL.at_hDcPtG | exact GlobalTheory.Fc.RL.at_hDcPtG | (intros; apply GlobalTheory.Fc.RL.at_hDcPtG <;> assumption)
end _root_.GlobalTheory.T
