-- Prove2me | solution 1 for GlobalTheory.LastSteps.chainDataGuarded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:48:57.355633+00:00
-- url     : https://prove2.me/submissions/56c1d01a-945c-44eb-beea-ee794090b80a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LastSteps_good_fhat
import Theorems.hex_75.hex_e8.Thm_GlobalTheory_LastSteps_splitAt
import Theorems.hex_f3.hex_62.Thm_GlobalTheory_LastSteps_fnMod_topDatum
import Theorems.hex_fa.hex_ab.Thm_GlobalTheory_LastSteps_fnModAt_facPen
import Theorems.hex_f3.hex_2b.Thm_GlobalTheory_LastSteps_fnModAt_facTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
namespace GlobalTheory.LastSteps
theorem _root_.solution : ChainDataGuarded := fun _ _ _ Ch sel _ mu cst _ hPr hc hm P hP =>
  ⟨fun _ hh => splitAt Ch sel mu cst hm P hP hh, fun _ hf => good_fhat sel mu cst hc P hP hf,
    fun _ hf => fnMod_topDatum Ch sel mu cst hc hm P hP hf,
    fun L al hh _ p₀ p Y _ => fnModAt_facPen Ch sel mu cst hm P hP L al hh p₀ p Y,
    fun _ hu p d _ hY => fnModAt_facTop Ch sel mu cst hPr hc hm P hP hu p d hY⟩
end GlobalTheory.LastSteps
