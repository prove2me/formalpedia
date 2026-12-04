-- Prove2me | solution 1 for GlobalTheory.T.doublingIntegral_jointHarmonic_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:04.575156+00:00
-- url     : https://prove2.me/submissions/a7a8a7ad-5c08-42c8-a9ea-28cd7f066f15

import Mathlib
import Definitions.hex_5f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPos
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPosStatement
import Theorems.hex_fc.hex_8c.Thm_GlobalTheory_DoublingPos_doubling_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → DiscreteSeriesPositivity X → admQ5 X → CoverHaarIntegration X → admQ7 → admQ8 → ArchimedeanRallisFirst X := by
  first | exact @GlobalTheory.DoublingPos.doubling_pos | exact GlobalTheory.DoublingPos.doubling_pos | (intros; apply GlobalTheory.DoublingPos.doubling_pos <;> assumption)
end _root_.GlobalTheory.T
