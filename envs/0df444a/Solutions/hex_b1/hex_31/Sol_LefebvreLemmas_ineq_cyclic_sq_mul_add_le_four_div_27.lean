-- Prove2me | solution 1 for LefebvreLemmas.ineq_cyclic_sq_mul_add_le_four_div_27
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:50:57.174484+00:00
-- url     : https://prove2.me/submissions/8ebac948-d378-480a-86d9-314155d9858b

import Mathlib
set_option autoImplicit false
theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    a ^ 2 * b + b ^ 2 * c + c ^ 2 * a + a * b * c ≤ 4 / 27 := by
  have H (x y z : ℝ) (hx : z ≤ x) (hy : z ≤ y) (hz : 0 ≤ z) :
      27*(x^2*y+y^2*z+z^2*x+x*y*z) ≤ 4*(x+y+z)^3 := by
    obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hx
    obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le hy
    have h₁ := mul_nonneg (sq_nonneg (u-2*v)) (show 0 ≤ 4*u+v by positivity)
    have h₂ := mul_nonneg hz (show 0 ≤ u^2-u*v+v^2 by nlinarith [sq_nonneg (u-v), sq_nonneg u, sq_nonneg v])
    linarith only [h₁,h₂]
  have hcube : (a+b+c)^3 = 1 := by rw [hs]; norm_num
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;> rcases le_total a c with hac | hca <;>
    first | linarith [H a b c (by linarith) (by linarith) hc] | linarith [H b c a (by linarith) (by linarith) ha] | linarith [H c a b (by linarith) (by linarith) hb]
