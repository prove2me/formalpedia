-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_hook_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:57.108265+00:00
-- url     : https://prove2.me/submissions/94bc9221-c4fd-4432-bb6c-7970b581de0f

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ef.hex_74.Thm_Formalism_MainNotions_flipTwoThree_b_nu_int
import Theorems.hex_d7.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_hook_eq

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) :
    hook (nuLift D u τ j) = Formalism.LogVandermondeBounds.flipTwoThree.hookF (nuN D u τ j) := by
  exact b_hook_eq _ fun i => by
    obtain ⟨z, hz0, hz⟩ := b_nu_int D u τ hj i
    rw [hz, Int.floor_intCast]
    exact hz0
end Formalism.MainNotions.flipTwoThree
