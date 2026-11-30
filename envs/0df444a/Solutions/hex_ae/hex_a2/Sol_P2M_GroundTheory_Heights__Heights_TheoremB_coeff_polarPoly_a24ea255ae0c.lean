-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:48.81969+00:00
-- url     : https://prove2.me/submissions/f2c524ad-0c85-4ec1-b7cb-af54e4cded97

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
theorem _root_.solution {σ R : Type*} [CommRing R] [Fintype σ] (Φ : MvPolynomial σ R →ₗ[R] R)
    (n : ℕ) (m : σ →₀ ℕ) : coeff m (polarPoly Φ n) = Φ (coeff m ((-outerDot σ R) ^ n)) := by
  classical
  unfold polarPoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
end GroundTheory.Heights₂.Heights.TheoremB
