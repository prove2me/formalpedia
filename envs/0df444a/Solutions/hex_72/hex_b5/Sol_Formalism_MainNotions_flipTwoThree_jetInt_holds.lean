-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.jetInt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:20:37.018731+00:00
-- url     : https://prove2.me/submissions/05ebd607-fb1b-4256-97ab-03ff57c0fd70

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_49.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_jetInt_of
import Theorems.hex_8f.hex_da.Thm_Formalism_MainNotions_flipTwoThree_gaussBessel_of
import Theorems.hex_51.hex_6f.Thm_Formalism_MainNotions_flipTwoThree_polyBessel_holds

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
open MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : Formalism.BasicNotions.D7) : JetInt D := by
  exact jetInt_of (gaussBessel_of polyBessel_holds) D
end Formalism.MainNotions.flipTwoThree
