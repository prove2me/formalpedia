-- Prove2me | solution 1 for GlobalTheory.mixedSpace_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:45.216979+00:00
-- url     : https://prove2.me/submissions/1c9d123f-be18-4fb3-9de8-0b29f52e112e

import Mathlib
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceTraceFormNondegenerate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Classical
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) x =
      ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re := by
  rw [Algebra.trace_eq_matrix_trace (mixedEmbedding.stdBasis F), Matrix.trace,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
      mixedEmbedding.stdBasis_apply_isReal]
    simp [mixedEmbedding.stdBasis]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      mixedEmbedding.stdBasis_apply_isComplex_fst, mixedEmbedding.stdBasis_apply_isComplex_snd]
    simp [mixedEmbedding.stdBasis, two_mul]
end GlobalTheory
