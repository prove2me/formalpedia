-- Prove2me | solution 1 for HKOT23.FiniteSampler.matrix_projector_operator
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:46.726854+00:00
-- url     : https://prove2.me/submissions/9a45bed1-05f4-4175-a9c3-2b15afc57ea5

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap InnerProductSpace

theorem solution {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) :
    let T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) P
    T.IsSymmetric ∧ T*T=T ∧ ‖1-T‖ ≤ 1 := by
  intro T
  let f := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hStar : star T = T := by
    change star (f P) = f P
    rw [← map_star]
    exact congrArg f hP
  have hId : T*T=T := by
    change f P*f P=f P
    rw [← map_mul,hPP]
  refine ⟨?_,hId,?_⟩
  · have H : IsSelfAdjoint T := hStar
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
      (show IsSelfAdjoint T.toLinearMap by
        change (star T).toLinearMap = T.toLinearMap
        rw [hStar])
  · let Q := 1-T
    have hQ : star Q = Q := by
      have hF : f ((1 : Matrix I I ℂ)-P) = Q := by simp [Q,T,f]
      have hP' : star P = P := hP
      have E : star ((1 : Matrix I I ℂ)-P) = 1-P := by rw [star_sub,star_one,hP']
      rw [← hF,← map_star,E]
    have hQQ : Q*Q=Q := by
      change (1-T)*(1-T)=1-T
      simp only [sub_mul,mul_sub,one_mul,mul_one,hId,sub_self,sub_zero]
    have H : ‖Q‖^2 = ‖Q‖ := by
      rw [pow_two,← CStarRing.norm_star_mul_self,hQ,hQQ]
    have h := norm_nonneg Q
    change ‖Q‖ ≤ 1
    nlinarith
