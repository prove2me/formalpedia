-- Prove2me | solution 1 for HKOT23.FiniteSampler.projected_energy_implies_contraction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:41.576872+00:00
-- url     : https://prove2.me/submissions/ff934be2-3df6-4ad1-8794-88af116ebc8a

import Mathlib

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T P : E →L[ℂ] E) (gamma : ℝ) (hg : 0 ≤ gamma) (hg' : gamma ≤ 1)
    (hT : T.IsSymmetric) (hP : P.IsSymmetric)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (hcomp : ‖1-P‖ ≤ 1)
    (hEnergy : ∀ x, P x = 0 →
      0 ≤ (inner ℂ (T x) x).re ∧ (inner ℂ (T x) x).re ≤ (1-gamma)*‖x‖^2) :
    ‖T-P‖ ≤ 1-gamma := by
  have hS : (T-P).IsSymmetric := by
    intro x y
    have H₁ : inner ℂ (T x) y = inner ℂ x (T y) := hT x y
    have H₂ : inner ℂ (P x) y = inner ℂ x (P y) := hP x y
    simp [inner_sub_left,inner_sub_right,H₁,H₂]
  rw [norm_eq_iSup_rayleighQuotient _ hS]
  apply ciSup_le
  intro x
  let y := (1-P) x
  have hey : y = x-P x := rfl
  have pP : P (P x) = P x := DFunLike.congr_fun hPP x
  have tP : T (P x) = P x := DFunLike.congr_fun hTP x
  have pT (z : E) : P (T z) = P z := DFunLike.congr_fun hPT z
  have hY : P y = 0 := by simp [hey,map_sub,pP]
  have hTy : (T-P) x = T y := by simp [hey,map_sub,tP]
  have hOrth : inner ℂ (T y) (P x) = 0 := by
    have H : inner ℂ (P (T y)) x = inner ℂ (T y) (P x) := hP (T y) x
    rw [← H,pT,hY,inner_zero_left]
  have hNormY : ‖y‖ ≤ ‖x‖ := ((1-P).le_opNorm x).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcomp (norm_nonneg x))
  have hI : inner ℂ ((T-P) x) x = inner ℂ (T y) y := by
    rw [hTy]
    have H := congrArg (inner ℂ (T y)) hey
    rw [inner_sub_right,hOrth,sub_zero] at H
    exact H.symm
  change |(inner ℂ ((T-P) x) x).re / ‖x‖^2| ≤ _
  rw [hI, abs_div,abs_of_nonneg (hEnergy y hY).1,abs_of_nonneg (sq_nonneg ‖x‖)]
  by_cases hx : x = 0
  · simp [hx,sub_nonneg.mpr hg']
  · apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
    exact (hEnergy y hY).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hNormY 2) (sub_nonneg.mpr hg'))
