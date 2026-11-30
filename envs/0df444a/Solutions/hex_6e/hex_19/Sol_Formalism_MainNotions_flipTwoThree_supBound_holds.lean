-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.supBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:13.312288+00:00
-- url     : https://prove2.me/submissions/f6a41ba4-4080-459c-877d-e67d88d0dbbf

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_71.hex_c9.Thm_Formalism_MainNotions_flipTwoThree_supBound_of_unfold
import Theorems.hex_5e.hex_fb.Thm_Formalism_MainNotions_flipTwoThree_supUnfold_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : ThetaSupremumBound D := by
  exact supBound_of_unfold D (supUnfold_holds D)
end Formalism.MainNotions.flipTwoThree
