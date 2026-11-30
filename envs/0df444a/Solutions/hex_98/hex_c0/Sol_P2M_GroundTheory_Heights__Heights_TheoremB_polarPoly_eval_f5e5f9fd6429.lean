-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_polarPoly_eval_f5e5f9fd6429
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:39:51.365796+00:00
-- url     : https://prove2.me/submissions/dfab7f90-f571-44f5-8e8f-c39e2f57781f

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1c.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDegPolyEvalX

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
theorem _root_.solution {σ R : Type*} [CommRing R] [Fintype σ]
    (Φ : MvPolynomial σ R →ₗ[R] R) (n : ℕ) (u : σ → R) :
    eval u (polarPoly Φ n) = Φ ((-∑ v : σ, C (u v) * X v) ^ n) := by
  set P : MvPolynomial σ (MvPolynomial σ R) := (-outerDot σ R) ^ n with hP
  let ψ : MvPolynomial σ (MvPolynomial σ R) →+* MvPolynomial σ R :=
    eval₂Hom (RingHom.id _) (fun v => C (u v))
  have hψ : ψ P = (-∑ v : σ, C (u v) * X v) ^ n := by
    simp [P, ψ, outerDot, map_pow, map_neg, map_sum]
  have hψ' : ψ P = ∑ m ∈ P.support, C (∏ i, u i ^ m i) * coeff m P := by
    change eval₂ (RingHom.id _) (fun v => C (u v)) P = _
    rw [eval₂_eq']
    refine sum_congr rfl fun m _ => ?_
    simp [map_prod, map_pow, mul_comm]
  rw [← hψ, hψ', map_sum]
  unfold polarPoly
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), C_mul', map_smul,
    smul_eq_mul, mul_comm]
end GroundTheory.Heights₂.Heights.TheoremB
