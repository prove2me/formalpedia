-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_wJ_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:10:42.151413+00:00
-- url     : https://prove2.me/submissions/a8faad87-8cb9-4114-945a-f70cc505f63a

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
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b b' Sc eta : ℝ} (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau)
    {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < D.R.m) : wJ D u τ j ≤ wJ D u τ j' := by
  induction j', hjj using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact le_trans (ih (by omega)) ((hw τ).2.2.2.1 n hj')
end Formalism.MainNotions.flipTwoThree
