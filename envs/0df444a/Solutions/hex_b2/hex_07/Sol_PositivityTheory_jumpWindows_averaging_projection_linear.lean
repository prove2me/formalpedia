-- Prove2me | solution 1 for PositivityTheory.jumpWindows.averaging_projection_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:48.080413+00:00
-- url     : https://prove2.me/submissions/f3117386-eff8-4534-99c4-e352c89066b5

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_97.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
import Theorems.hex_c4.hex_40.Thm_PositivityTheory_jumpWindows_AveragingProjection_P_zero
import Theorems.hex_37.hex_b0.Thm_PositivityTheory_jumpWindows_AveragingProjection_P_add
import Theorems.hex_e9.hex_92.Thm_PositivityTheory_jumpWindows_AveragingProjection_P_smul
import Theorems.hex_e1.hex_26.Thm_PositivityTheory_jumpWindows_AveragingProjection_P_rt
import Theorems.hex_b8.hex_8c.Thm_PositivityTheory_jumpWindows_AveragingProjection_isClosed_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open AveragingProjection
namespace PositivityTheory.jumpWindows
theorem _root_.solution : G2a := by
  intro E _ _ _ a ψ _
  refine ⟨{ carrier := {φ | P ψ φ}, add_mem' := P_add, zero_mem' := P_zero, smul_mem' := P_smul },
    isClosed_P, fun g φ h => P_rt g h, fun φ => Iff.rfl⟩
end PositivityTheory.jumpWindows
