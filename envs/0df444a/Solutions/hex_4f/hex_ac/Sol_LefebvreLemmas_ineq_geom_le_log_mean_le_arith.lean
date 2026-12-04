-- Prove2me | solution 1 for LefebvreLemmas.ineq_geom_le_log_mean_le_arith
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:27.303587+00:00
-- url     : https://prove2.me/submissions/e55ab7b8-d8e5-402e-a788-9613ef7aa5be

import Mathlib

set_option autoImplicit false

private lemma key (t : ℝ) (ht : 1 ≤ t) : 2 * Real.log t ≤ t - t⁻¹ := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => s - s⁻¹ - 2 * Real.log s)
      (1 - -(s ^ 2)⁻¹ - 2 * s⁻¹) s := by
    intro s hs
    exact ((hasDerivAt_id' s).sub (hasDerivAt_inv hs.ne')).sub
      ((Real.hasDerivAt_log hs.ne').const_mul 2)
  have hm : MonotoneOn (fun s => s - s⁻¹ - 2 * Real.log s) (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 1 - -(s ^ 2)⁻¹ - 2 * s⁻¹)
      (convex_Ici 1) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ici.1 hs]
      exact (hd s hs').continuousAt.continuousWithinAt
    · rw [interior_Ici] at hs
      have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ioi.1 hs]
      exact (hd s hs').hasDerivWithinAt
    · rw [interior_Ici] at hs
      have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ioi.1 hs]
      have e : 1 - -(s ^ 2)⁻¹ - 2 * s⁻¹ = ((s - 1) / s) ^ 2 := by field_simp; ring
      simp only [e]
      positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp at this
  linarith

theorem solution (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Real.sqrt (a * b) ≤ (b - a) / (Real.log b - Real.log a) ∧
      (b - a) / (Real.log b - Real.log a) ≤ (a + b) / 2 := by
  have hb : 0 < b := by linarith
  set s := Real.sqrt (b / a) with hs
  have hs2 : s ^ 2 = b / a := Real.sq_sqrt (by positivity)
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt (by norm_num), one_pow]
    exact (one_lt_div ha).2 hab
  have hbs : b = a * s ^ 2 := by rw [hs2]; field_simp
  have hlog : Real.log b - Real.log a = 2 * Real.log s := by
    rw [hbs, Real.log_mul ha.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hsqrt : Real.sqrt (a * b) = a * s := by
    rw [hbs, show a * (a * s ^ 2) = (a * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hls : 0 < Real.log s := Real.log_pos hs1
  rw [hsqrt, hlog, hbs]
  have k1 := key s hs1.le
  have k2 := Real.le_log_one_add_of_nonneg (show 0 ≤ s ^ 2 - 1 by nlinarith)
  rw [show 1 + (s ^ 2 - 1) = s ^ 2 by ring, Real.log_pow, div_le_iff₀ (by nlinarith)] at k2
  push_cast at k2
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left k1 (by linarith : (0 : ℝ) ≤ s)
    rw [mul_sub, mul_inv_cancel₀ (by linarith)] at h1
    have h2 : s * (2 * Real.log s) ≤ s ^ 2 - 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left k2 ha.le]
