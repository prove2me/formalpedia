-- Prove2me | solution 1 for GlobalTheory.transpose_mul_diagonal_mul_map_star_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:41.136945+00:00
-- url     : https://prove2.me/submissions/410b1ef3-73c1-4e0b-8406-1918a66a73f3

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution (j : n → ℂ) (g : Matrix n m ℂ) (k l : m) :
    (gᵀ * diagonal j * g.map star) k l = ∑ a, j a * (g a k * star (g a l)) := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, transpose_apply, map_apply]
  ring
end GlobalTheory
