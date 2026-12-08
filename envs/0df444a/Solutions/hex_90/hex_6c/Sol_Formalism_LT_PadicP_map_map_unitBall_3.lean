-- Prove2me | solution 3 for Formalism.LT.PadicP.map_map_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:08.060148+00:00
-- url     : https://prove2.me/submissions/5136f1c9-35b3-45aa-84f7-0d7d29ce0cca

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_31.hex_08.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_IsHomOfSubstEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.LT Formalism.LT.PadicP
open Formalism.G
theorem solution (p : ℕ) [Fact p.Prime] (F : FormalGroup (unitBall ℚ_[p])) :
    (F.map (unitBallEquiv p).toRingHom).map PadicInt.Coe.ringHom = F.map (unitBall ℚ_[p]).subtype := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold F.map; try unfold unitBallEquiv; try unfold toRingHom; first | rfl | omega | ring | norm_num | simp_all | grind)
