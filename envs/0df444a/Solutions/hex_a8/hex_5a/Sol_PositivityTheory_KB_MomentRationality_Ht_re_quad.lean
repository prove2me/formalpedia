-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.re_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:33:42.782605+00:00
-- url     : https://prove2.me/submissions/f59c87eb-24b8-44b0-9609-2d49a2577a7b

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
import Theorems.hex_fa.hex_31.Thm_PositivityTheory_KB_MomentRationality_Ht_re_star_dot_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution (A : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, re_star_dot_self]
end PositivityTheory.KB.MomentRationality.Ht
