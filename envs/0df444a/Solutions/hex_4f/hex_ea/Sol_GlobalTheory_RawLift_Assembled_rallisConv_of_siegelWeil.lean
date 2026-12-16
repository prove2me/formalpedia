-- Prove2me | solution 1 for GlobalTheory.RawLift.Assembled.rallisConv_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:38.800578+00:00
-- url     : https://prove2.me/submissions/eebe88d3-2471-43e8-acd6-1db06ab6d58d

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_a4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvOfSteps
import Definitions.hex_fe.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SwSection
import Definitions.hex_d0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralNeTopOfBounds
import Definitions.hex_7c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TermInv
import Definitions.hex_41.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KerAbsOfCuspRapidDecay
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspKillHolds
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OmRatInvApply
import Definitions.hex_21.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RallisConvOfHypotheses
import Theorems.hex_74.hex_05.Thm_GlobalTheory_CuspKillProof_cuspKill_holds
import Theorems.hex_a7.hex_0a.Thm_GlobalTheory_EisAbsPf_eisAbs
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_RawLift_Move_termMove
import Theorems.hex_e9.hex_f4.Thm_GlobalTheory_RawLift_kerAbs_of_cuspRapidDecay
import Theorems.hex_b8.hex_dc.Thm_GlobalTheory_RawLift_rallisConv_of_steps
import Theorems.hex_5e.hex_a9.Thm_GlobalTheory_SWPairProof_swPair
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_TermInvProof_termInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Assembled
namespace GlobalTheory.RawLift.Assembled
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.WeilSiegelFormulaUnitary →
    ∀ D : D7, GlobalTheory.RawLift.RallisConv D :=
  fun hP hW D => GlobalTheory.RawLift.rallisConv_of_steps D (GlobalTheory.SWPairProof.swPair hW D) (GlobalTheory.EisAbsPf.eisAbs hP D)
    (GlobalTheory.RawLift.kerAbs_of_cuspRapidDecay hP D) (GlobalTheory.RawLift.Move.termMove D) (GlobalTheory.TermInvProof.termInv D)
    (GlobalTheory.CuspKillProof.cuspKill_holds D)
end GlobalTheory.RawLift.Assembled
