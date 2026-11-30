-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_nuN_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:33:37.516497+00:00
-- url     : https://prove2.me/submissions/1d4753c1-2814-4c5c-a9aa-d4645962756c

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ef.hex_74.Thm_Formalism_MainNotions_flipTwoThree_b_nu_int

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) (i : Fin (D.R.N j)) :
    ((nuN D u τ j i : ℕ) : ℝ) = (lamLiftN D u τ i : ℝ) + (wJ D u τ j : ℝ) := by
  obtain ⟨z, hz, he⟩ := b_nu_int D u τ hj i
  unfold nuN
  rw [he, Int.floor_intCast]
  have h1 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast congrArg (fun y : ℤ => (y : ℝ)) (Int.toNat_of_nonneg hz)
  rw [h1]
  have h2 : ((nuLift D u τ j i : ℚ) : ℝ) = (z : ℝ) := by rw [he]; push_cast; rfl
  rw [← h2]
  unfold nuLift
  push_cast
  rfl
end Formalism.MainNotions.flipTwoThree
