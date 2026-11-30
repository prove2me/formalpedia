-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.diag_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:29:41.264904+00:00
-- url     : https://prove2.me/submissions/3dd80c5e-9a4d-48bf-bf09-fe56b56055be

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
theorem _root_.solution {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    (Aᴴ * M * A) a a = star (fun i => A i a) ⬝ᵥ (M *ᵥ fun i => A i a) := by
  simp only [mul_apply, dotProduct, mulVec, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
