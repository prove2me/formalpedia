-- Prove2me | solution 1 for Noba2021.Bridges.finiteCutoffTimeRemainderShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:19:03.104787+00:00
-- url     : https://prove2.me/submissions/36f172ca-8e9c-4b67-87c8-2a3f41158a94

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (b C E u v L r m t : ℝ)
    (hC : 0  ≤  C) (hE : 0  ≤  E) (hu : 0  ≤  u) (hv : 0  ≤  v)
    (hL : 0  ≤  L) (hr : 0  ≤  r) (hm : 0  ≤  m) (ht : t ∈ Icc (0:ℝ) 1) :
    let R₁ := E/2*(b*t)^2+4*C*((|b * t|) ^ 3+(Real.sqrt t)^3*v)
    let R₂ := 2*L*r*m*t^2
    let R₃ := t*2*L*r*(|b * t|+(Real.sqrt t)*u)
    let K := E/2*b^2+4*C*((|b|) ^ 3+v)+2*L*r*m+2*L*r*(|b| + u)
    0  ≤  K ∧ R₁+R₂+R₃ ≤ K*(t*Real.sqrt t) := by
  dsimp only
  let s := Real.sqrt t
  have hs : 0  ≤  s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := (Real.sqrt_le_one).mpr ht.2
  have hsq : s^2=t := Real.sq_sqrt ht.1
  have hts : t ≤ s := by
    have H := mul_le_mul_of_nonneg_left hs₁ hs
    nlinarith
  have h₂ : t^2 ≤ t*s := by nlinarith [mul_le_mul_of_nonneg_left hts ht.1]
  have h₃ : t^3 ≤ t*s := by
    have H := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg t)
    nlinarith
  have h₄ : s^3=t*s := by linear_combination s*hsq
  have h₅ : (|b * t|) ^ 3=(|b|) ^ 3*t^3 := by rw [abs_mul,abs_of_nonneg ht.1,mul_pow]
  have h₆ : |b * t|=|b| *t := by rw [abs_mul,abs_of_nonneg ht.1]
  refine ⟨by positivity,?_⟩
  change E/2*(b*t)^2+4*C*((|b * t|) ^ 3+s^3*v) + 2*L*r*m*t^2 +
    t*2*L*r*(|b * t|+s*u)  ≤  _
  rw [h₅,h₆,h₄,mul_pow]
  have H₂ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  E/2*b^2 by positivity)
  have H₃ := mul_le_mul_of_nonneg_left h₃ (show 0  ≤  4*C*(|b|) ^ 3 by positivity)
  have H₄ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  2*L*r*m by positivity)
  have H₅ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  2*L*r*|b| by positivity)
  unfold s at *
  linarith
