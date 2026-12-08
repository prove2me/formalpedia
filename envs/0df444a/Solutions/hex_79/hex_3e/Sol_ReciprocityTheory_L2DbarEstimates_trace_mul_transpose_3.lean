-- Prove2me | solution 3 for ReciprocityTheory.L2DbarEstimates.trace_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:25.521489+00:00
-- url     : https://prove2.me/submissions/53621b0c-8603-42ab-bc3c-d0cb7dbd61a8

import Mathlib
import Definitions.hex_89.hex_f5.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_Matrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
variable {p : ℕ}
theorem solution {n : ℕ} (A V : Matrix (Fin p) (Fin n) ℂ) :
    trace (A * Vᵀ) = ∑ i, ∑ k, A i k * V i k := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold trace; first | rfl | omega | ring | norm_num | simp_all | grind)
