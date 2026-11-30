-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.sum_norm_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:33.313624+00:00
-- url     : https://prove2.me/submissions/b205cd8e-bd8f-43fc-b2a5-c594ee873ef4

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
import Theorems.hex_fa.hex_31.Thm_PositivityTheory_KB_MomentRationality_Ht_re_star_dot_self
import Theorems.hex_a8.hex_5a.Thm_PositivityTheory_KB_MomentRationality_Ht_re_quad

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
theorem _root_.solution {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (u : n → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [← re_quad, ← re_star_dot_self]
  have h : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 hU
  rw [h, one_mulVec]
end PositivityTheory.KB.MomentRationality.Ht
