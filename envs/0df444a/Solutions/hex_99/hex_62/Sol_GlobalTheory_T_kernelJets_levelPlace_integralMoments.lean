-- Prove2me | solution 1 for GlobalTheory.T.kernelJets_levelPlace_integralMoments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:35.878365+00:00
-- url     : https://prove2.me/submissions/af64447a-3c60-4111-8486-a423fc4059d0

import Mathlib
import Definitions.hex_0e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMoments
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMomentsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_08.hex_e5.Thm_GlobalTheory_MomTop_jetMoments


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.JetMoments := by
  first | exact @GlobalTheory.MomTop.jetMoments | exact GlobalTheory.MomTop.jetMoments | (intros; apply GlobalTheory.MomTop.jetMoments <;> assumption)
end _root_.GlobalTheory.T
