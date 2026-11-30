-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_re_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:59.983414+00:00
-- url     : https://prove2.me/submissions/e379bdd2-2ec3-4745-bb31-466b69c751e3

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
import Theorems.hex_a6.hex_36.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : n → ℂ) :
    (star b ⬝ᵥ (A *ᵥ a)).re = (star a ⬝ᵥ (A *ᵥ b)).re := by
  rw [herm_swap A hA a b]
  simp
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
