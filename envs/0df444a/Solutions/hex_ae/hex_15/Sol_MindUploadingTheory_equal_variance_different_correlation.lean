-- Prove2me | solution 1 for MindUploadingTheory.equal_variance_different_correlation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:47:21.581334+00:00
-- url     : https://prove2.me/submissions/d4764a76-eafe-42d2-bfc6-954f110fe2e5

import Mathlib

theorem key (u : ℝ) (hu : 0 < u) : 2 * (Real.exp u - 1) < u * (Real.exp u + 1) := by
  let k : ℝ → ℝ := fun u => u * (Real.exp u + 1) - 2 * (Real.exp u - 1)
  have hk : ∀ x : ℝ, HasDerivAt k (1 + (x - 1) * Real.exp x) x := by
    intro x
    have h := ((hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
    refine h.congr_deriv ?_
    simp; ring
  have hmono : StrictMonoOn k (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x => (hk x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hk x).deriv]
      have h1 := Real.add_one_lt_exp (show -x ≠ 0 by simp; exact hx.ne')
      have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu.le) hu
  simp [k] at this
  linarith

theorem solution (v a b T : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hab : a < b) (hT : 0 < T) :
    2*v*(T/b - (1-Real.exp (-b*T))/b^2) <
      2*v*(T/a - (1-Real.exp (-a*T))/a^2) := by
  let h : ℝ → ℝ := fun x => T / x - (1 - Real.exp (-x*T)) / x^2
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt h ((-T*x*(1+Real.exp (-x*T)) + 2*(1-Real.exp (-x*T)))/x^3) x := by
    intro x hx
    have hx' : x ≠ 0 := hx.ne'
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x*T)) (Real.exp (-x*T) * (-T)) x := by
      have := ((hasDerivAt_id x).neg.mul_const T).exp
      simpa using this
    have h1 : HasDerivAt (fun x : ℝ => T / x) (-T / x^2) x := by
      have := (hasDerivAt_inv hx').const_mul T
      simpa [div_eq_mul_inv, neg_div, mul_neg] using this
    have h2 := ((he.const_sub 1).div (hasDerivAt_pow 2 x) (pow_pos hx 2).ne')
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  have hanti : StrictAntiOn h (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hd x hx).deriv]
      have hk := key (x*T) (mul_pos hx hT)
      have hxT : Real.exp (-x*T) * Real.exp (x*T) = 1 := by rw [← Real.exp_add]; simp
      have hp := Real.exp_pos (x*T)
      have hq := Real.exp_pos (-x*T)
      apply div_neg_of_neg_of_pos _ (pow_pos hx 3)
      nlinarith [mul_pos hq hp]
  have := hanti (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 (ha.trans hab)) hab
  simp only [h] at this
  nlinarith
