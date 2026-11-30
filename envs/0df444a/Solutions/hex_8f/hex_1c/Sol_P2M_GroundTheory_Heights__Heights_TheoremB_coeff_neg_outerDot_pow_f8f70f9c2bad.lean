-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:46.756383+00:00
-- url     : https://prove2.me/submissions/1d1cccbc-1ed6-41f9-9efe-afee103e2af8

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_48.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCFlPos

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
theorem _root_.solution (σ : Type*) [Fintype σ] (m : σ →₀ ℕ) (n : ℕ) :
    coeff m ((-outerDot σ ℚ) ^ n) =
      if m.sum (fun _ e => e) = n then monomial m ((-1) ^ n * (m.multinomial : ℚ)) else 0 := by
  have hdot : outerDot σ ℚ =
      ∑ v, (X v : MvPolynomial σ ℚ) • (X v : MvPolynomial σ (MvPolynomial σ ℚ)) := by
    unfold outerDot
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_C_mul, mul_comm]
  have hneg : (-outerDot σ ℚ) ^ n = C ((-1) ^ n) * outerDot σ ℚ ^ n := by
    rw [show (C ((-1 : MvPolynomial σ ℚ) ^ n) : MvPolynomial σ (MvPolynomial σ ℚ)) = (-1) ^ n by
      simp]
    exact neg_pow (outerDot σ ℚ) n
  rw [hneg, coeff_C_mul, hdot, coeff_linearCombination_X_pow_of_fintype]
  split_ifs with h
  · rw [monomial_eq, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  · rw [mul_zero]
end GroundTheory.Heights₂.Heights.TheoremB
