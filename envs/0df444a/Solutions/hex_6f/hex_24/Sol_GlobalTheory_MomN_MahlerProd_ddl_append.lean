-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.ddl_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:38.105936+00:00
-- url     : https://prove2.me/submissions/a9dc5d8f-a55c-4c1e-84e4-008d24f2633f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} (v : κ → V) (f : V → ℂ) (L L' : List κ) :
    ddl v (L ++ L') f = ddl v L (ddl v L' f) := by
  simp [ddl, List.foldr_append]
end GlobalTheory.MomN.MahlerProd
