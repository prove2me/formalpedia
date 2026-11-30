-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:51.233606+00:00
-- url     : https://prove2.me/submissions/d7b3bb60-c54e-4842-aa67-196f57133afa

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd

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
    star b ⬝ᵥ (A *ᵥ a) = star (star a ⬝ᵥ (A *ᵥ b)) := by
  rw [Matrix.star_dotProduct a (A *ᵥ b), star_star, Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
