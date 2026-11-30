-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.geom_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:35:17.203532+00:00
-- url     : https://prove2.me/submissions/244e53e4-d346-4018-b293-1b86549919de

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (K L : ℝ) (hL : 1 < L) (j : ℕ) :
    (∑ a ∈ Finset.range j, K / L ^ a) + K * L / ((L - 1) * L ^ j) = K * L / (L - 1) := by
  have hL0 : L ≠ 0 := by positivity
  have hL1 : L - 1 ≠ 0 := by
    intro h
    linarith
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp : L ^ n ≠ 0 := pow_ne_zero _ hL0
    have key : K / L ^ n + K * L / ((L - 1) * L ^ (n + 1)) = K * L / ((L - 1) * L ^ n) := by
      rw [pow_succ]
      field_simp <;> ring
    linarith [ih, key]
end Formalism.RepresentationBoundsCohomology.N2
