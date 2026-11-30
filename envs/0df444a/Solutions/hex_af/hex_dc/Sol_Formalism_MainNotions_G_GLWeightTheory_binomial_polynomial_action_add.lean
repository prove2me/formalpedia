-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.binomial_polynomial_action_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:49.31795+00:00
-- url     : https://prove2.me/submissions/0291963d-d93e-4fea-813c-3210c836a4a1

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} {a : Fin n} {g h : ℤ → ℤ} (hg : ActsByIntegralPolynomial E a g) (hh : ActsByIntegralPolynomial E a h) :
    ActsByIntegralPolynomial E a (fun z => g z + h z) := by
  obtain ⟨u, hu, hux⟩ := hg
  obtain ⟨v, hv, hvx⟩ := hh
  refine ⟨u + v, Subring.add_mem _ hu hv, fun ν x hx => ?_⟩
  rw [LinearMap.add_apply, hux ν x hx, hvx ν x hx, ← add_smul]
  congr 1
  push_cast
  ring
end Formalism.MainNotions.G.GLWeightTheory
