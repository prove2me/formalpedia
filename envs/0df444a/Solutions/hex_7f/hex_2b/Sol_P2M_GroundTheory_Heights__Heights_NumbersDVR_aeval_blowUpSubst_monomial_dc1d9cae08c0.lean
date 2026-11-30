-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_monomial_dc1d9cae08c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:15.770357+00:00
-- url     : https://prove2.me/submissions/2a766b42-7793-42d4-bbfe-18898ce275dd

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Theorems.hex_b7.hex_00.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_blowUpSubst_eq_C_mul_X_pow_cfb65c691bc9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (P : Ideal (MRing ι R)) (u : J → MRing ι R)
    (d : (Σ o, extIdx ι J o) →₀ ℕ) (c : R) :
    aeval (blowUpSubst P u) (monomial d c) =
      Polynomial.C (blowUpEval P u (monomial d c)) *
        Polynomial.X ^ (Finsupp.weight (blockWeight (extIdx ι J)) d none) := by
  have key : ∃ q, aeval (blowUpSubst P u) (monomial d c) =
      Polynomial.C q * Polynomial.X ^ (Finsupp.weight (blockWeight (extIdx ι J)) d none) := by
    refine ⟨algebraMap R _ c * ∏ v ∈ d.support, blowUpEval P u (X v) ^ d v, ?_⟩
    have hp : ∀ (y : MRing ι R ⧸ P) (e k : ℕ),
        (Polynomial.C y * Polynomial.X ^ e) ^ k = Polynomial.C (y ^ k) * Polynomial.X ^ (e * k) := by
      intro y e k
      rw [map_pow, pow_mul]
      ring
    rw [aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod]
    simp_rw [blowUpSubst_eq_C_mul_X_pow, hp]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul]
    refine congrArg₂ (· * ·) rfl (congrArg _ ?_)
    rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [mul_comm]
  obtain ⟨q, hq⟩ := key
  rw [hq]
  congr 2
  change q = Polynomial.eval 1 (aeval (blowUpSubst P u) (monomial d c))
  rw [hq]
  simp
end GroundTheory.Heights₂.Heights.NumbersDVR
