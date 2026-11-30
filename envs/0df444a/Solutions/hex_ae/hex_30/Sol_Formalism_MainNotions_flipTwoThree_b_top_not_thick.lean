-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_top_not_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:45.658226+00:00
-- url     : https://prove2.me/submissions/a7126007-9ad1-4817-a4f1-699a070fe026

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_29.hex_5b.Thm_Formalism_BasicNotions_factTopsThick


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
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (h : IsTop D τ) : ¬ IsThick D τ :=
  Finset.disjoint_left.1 (Formalism.BasicNotions.factTopsThick D.R D.host).2.2.1 h
end Formalism.MainNotions.flipTwoThree
