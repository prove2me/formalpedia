-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_map_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:17:06.600059+00:00
-- url     : https://prove2.me/submissions/e50b3e08-7cfe-4f7a-9bf1-b691d3066bb8

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq m]
namespace GlobalTheory
theorem _root_.solution (A : Matrix m n ℂ) : ‖A.map star‖ = ‖A‖ := by
  have key : ∀ B : Matrix m n ℂ, ‖B.map star‖ ≤ ‖B‖ := by
    intro B
    rw [l2_opNorm_def (B.map star)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := l2_opNorm_mulVec B (WithLp.toLp 2 (star x.ofLp))
    have h1 : ‖(WithLp.toLp 2 (star x.ofLp) : EuclideanSpace ℂ n)‖ = ‖x‖ := by
      simp [EuclideanSpace.norm_eq]
    rw [h1] at h
    refine le_trans (le_of_eq ?_) h
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← norm_star]
    congr 1
    simp [toEuclideanLin, mulVec, dotProduct]
  refine le_antisymm (key A) ?_
  have := key (A.map star)
  rwa [show (A.map star).map star = A by ext; simp] at this
end GlobalTheory
