-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.norm_sq_le_hsNormSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:24:38.43699+00:00
-- url     : https://prove2.me/submissions/bd1d1ecd-d0ce-49fb-9139-739dcc3c0891

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace GlobalTheory.DiscreteSum
theorem _root_.solution {T : H →L[ℂ] K} (h : IsHilbertSchmidt T) : ‖T‖ ^ 2 ≤ hsNormSq T := by
  have h0 : 0 ≤ hsNormSq T := tsum_nonneg fun _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt h0]
  refine hasSum_le (fun j => ?_) (hasSum_norm_inner_sq (stdBasis K) (T x))
    ((hasSum_adjoint (stdBasis H) (stdBasis K) (h.hasSum (stdBasis H))).mul_right (‖x‖ ^ 2))
  rw [← adjoint_inner_left, ← mul_pow]
  gcongr
  exact norm_inner_le_norm _ _
end GlobalTheory.DiscreteSum
