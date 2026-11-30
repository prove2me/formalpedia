-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:30.335893+00:00
-- url     : https://prove2.me/submissions/7306135a-2cec-4616-91b5-64021bfb06bb

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Theorems.hex_fd.hex_47.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (τ : Fin d.f) (u : Idx d → ℚ) :
    ∑ i : Fin d.N, pderiv (τ, i) (lineClass d u ^ (d.D + 1)) =
      C (-((d.D + 1 : ℕ) : ℚ) * ∑ i : Fin d.N, u (τ, i)) * lineClass d u ^ d.D := by
  simp only [pderiv_pow, pderiv_lineClass, Nat.add_sub_cancel]
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_neg, map_natCast]
  ring
end GroundTheory.Heights₂.Heights.TheoremB
