-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_placeTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:30:24.968795+00:00
-- url     : https://prove2.me/submissions/edb09e8b-14e1-4742-8f66-d7241dd74f88

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_57.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_b_hook_nu
import Theorems.hex_5e.hex_23.Thm_Formalism_MainNotions_flipTwoThree_b_absQ_nu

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) (lo : ℝ) :
    Real.log (hook (nuLift D u τ j)) - (absQ (nuLift D u τ j) : ℝ) * lo =
      Formalism.HermitianLattices.TraceIntegrality.placeTerm (nuN D u τ j) lo := by
  unfold Formalism.HermitianLattices.TraceIntegrality.placeTerm
  rw [b_hook_nu D u τ hj, b_absQ_nu D u τ hj]
end Formalism.MainNotions.flipTwoThree
