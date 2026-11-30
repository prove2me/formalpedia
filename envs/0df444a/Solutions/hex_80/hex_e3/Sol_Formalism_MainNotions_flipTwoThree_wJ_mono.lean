-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wJ_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:18.651288+00:00
-- url     : https://prove2.me/submissions/fd51a242-5827-4cad-beaf-2df1b8e90cc6

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b b' Sc eta : ℝ} (hW : Wts D u Cn x b b' Sc eta)
    (τ : D.what₂.Tau) : ∀ j, j < D.R.m → wJ D u τ 0 ≤ wJ D u τ j
  | 0, _ => le_rfl
  | j + 1, h => le_trans (solution hW τ j (by omega)) ((hW τ).2.2.2.1 j h)
end Formalism.MainNotions.flipTwoThree
