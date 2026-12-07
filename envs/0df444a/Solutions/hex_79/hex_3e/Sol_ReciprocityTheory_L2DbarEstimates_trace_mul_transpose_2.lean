-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.trace_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:22.921487+00:00
-- url     : https://prove2.me/submissions/ca368be3-7ea1-478d-9348-cd24be094205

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
