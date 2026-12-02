-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.onePosition_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:20:47.066772+00:00
-- url     : https://prove2.me/submissions/50d4cb79-363d-4c15-a20e-6032ef1ddaf1

import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (γ : OneWord n) (ht : t < n) :
    onePosition γ (t + 1) = onePosition γ t + signValue (γ ⟨t, ht⟩) := by
  simp [onePosition, oneStepAt, Finset.sum_range_succ, ht]
end SquareMaximality.ClosedWalk
