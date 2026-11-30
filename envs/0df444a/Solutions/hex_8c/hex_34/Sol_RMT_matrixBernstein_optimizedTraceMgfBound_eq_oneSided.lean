-- Prove2me | solution 1 for RMT.matrixBernstein_optimizedTraceMgfBound_eq_oneSided
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:09.87977+00:00
-- url     : https://prove2.me/submissions/44097c3a-4f17-4a38-9c24-a428c235744a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_7e.hex_2b.Thm_RMT_matrixBernstein_chernoffExponent_optimizingLambda

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    (n : ℕ) {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
        ((n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq)) =
      matrixBernsteinOneSidedTailBound n σ_sq K t := by
  have hexp :=
    matrixBernstein_chernoffExponent_optimizingLambda
      (σ_sq := σ_sq) (K := K) (t := t) hσ hK ht
  calc
    Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
        ((n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq))
        = (n : ℝ) *
            (Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
              Real.exp
                (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
                  σ_sq)) := by
          ring
    _ = (n : ℝ) *
          Real.exp
            (-(matrixBernsteinOptimizingLambda σ_sq K t * t) +
              matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
                σ_sq) := by
          rw [Real.exp_add]
    _ = matrixBernsteinOneSidedTailBound n σ_sq K t := by
          rw [hexp]
          rfl
end RMT
