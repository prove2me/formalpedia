-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weightSpaces_span_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:39.80932+00:00
-- url     : https://prove2.me/submissions/e7053d76-004b-44b1-ab49-a3aeedb667e5

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hWt : MonomialsAreWeightVectors) : (⨆ mu, weightSp (glOps R n LL S) mu) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [x.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  exact Submodule.mem_iSup_of_mem (wtS LL S m) ((hWt R ι LL n S).1 m _)
end Formalism.MainNotions.G.GLWeightTheory
