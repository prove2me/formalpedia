-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_absQ_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:41.812488+00:00
-- url     : https://prove2.me/submissions/5ade8b10-0d54-4d72-83f9-1cfce25628af

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_78.hex_ea.Thm_Formalism_MainNotions_flipTwoThree_b_nuN_cast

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
    ((absQ (nuLift D u τ j) : ℚ) : ℝ) = ∑ i, ((nuN D u τ j i : ℕ) : ℝ) := by
  unfold absQ
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b_nuN_cast D u τ hj i]
  unfold nuLift
  push_cast
  rfl
end Formalism.MainNotions.flipTwoThree
