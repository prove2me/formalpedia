-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:00:14.373571+00:00
-- url     : https://prove2.me/submissions/0471fba9-d9d5-4aa6-8f44-5a03cf91963d

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {s : ℕ} {y : Fin s → AlgebraicClosure ℚ}
    (hy : ∀ j, IsIntegral ℤ (y j)) {d : ℕ} {q : MvPolynomial (Fin s) ℚ} (hq : ClearsDen d q) :
    IsIntegral ℤ ((d : AlgebraicClosure ℚ) * aeval y q) := by
  rw [← mem_integralClosure_iff, MvPolynomial.aeval_def, eval₂_eq, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun μ _ ↦ ?_
  obtain ⟨k, hk⟩ := hq μ
  have h1 : (d : AlgebraicClosure ℚ) * (algebraMap ℚ (AlgebraicClosure ℚ) (q.coeff μ) *
      ∏ i ∈ μ.support, y i ^ μ i) = (k : AlgebraicClosure ℚ) * ∏ i ∈ μ.support, y i ^ μ i := by
    rw [← mul_assoc]
    congr 1
    have h2 : (d : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ) := by simp
    rw [h2, ← map_mul, hk, map_intCast]
  rw [h1]
  exact Subalgebra.mul_mem _ (intCast_mem _ k)
    (Subalgebra.prod_mem _ fun i _ ↦ Subalgebra.pow_mem _ (by rw [mem_integralClosure_iff]; exact hy i) _)
end GroundTheory.Heights₂.Heights
