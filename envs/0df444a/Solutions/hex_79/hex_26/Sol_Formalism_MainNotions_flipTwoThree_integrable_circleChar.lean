-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.integrable_circleChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:54:28.373509+00:00
-- url     : https://prove2.me/submissions/ea668ff6-6623-4396-bb73-6ff3dd1e7946

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_11.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_norm_circleChar
import Theorems.hex_df.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_continuous_circleChar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (k : ℤ) : Integrable (E1 k) mu1 := by
  exact Integrable.mono' (integrable_const (1 : ℝ)) (continuous_circleChar k).aestronglyMeasurable
    (ae_of_all _ fun t => (norm_circleChar k t).le)
end Formalism.MainNotions.flipTwoThree
