-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.gg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:15:22.459212+00:00
-- url     : https://prove2.me/submissions/e945aef1-1442-4790-82be-ec46dab6da1f

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : 0 < gg D := by
  unfold gg
  exact mul_pos (Nat.cast_pos.mpr (D.host.g_prime 0).pos) (Nat.cast_pos.mpr (D.host.g_prime 1).pos)
end Formalism.MainNotions.BridgeLemma
