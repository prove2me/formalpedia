-- Prove2me | solution 1 for LefebvreVariations.sendov_degree_four
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-02T00:15:11.317742+00:00
-- url     : https://prove2.me/submissions/404b136d-9271-432e-80d4-70aecdf14636

import Mathlib

set_option autoImplicit false

open Polynomial

namespace Sendov4Aux

/-- Real lemma: three numbers `≥ y` with product `≤ 1/4` have sum of squares `≤ 3y`,
for `1/2 ≤ y ≤ 1`. -/
theorem real_key (y q1 q2 q3 : ℝ) (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    (h1 : y ≤ q1) (h2 : y ≤ q2) (h3 : y ≤ q3) (hq : q1 * q2 * q3 ≤ 1 / 4) :
    q1 ^ 2 + q2 ^ 2 + q3 ^ 2 ≤ 3 * y := by
  have y0 : 0 < y := by linarith
  have p1 : 0 < q1 := by linarith
  have p2 : 0 < q2 := by linarith
  have p3 : 0 < q3 := by linarith
  have m1 : y ^ 2 ≤ q1 ^ 2 := pow_le_pow_left₀ y0.le h1 2
  have m2 : y ^ 2 ≤ q2 ^ 2 := pow_le_pow_left₀ y0.le h2 2
  have m3 : y ^ 2 ≤ q3 ^ 2 := pow_le_pow_left₀ y0.le h3 2
  -- `(s₁ - m)(s₂ - m) ≥ 0`
  have A : 0 ≤ (q1 ^ 2 - y ^ 2) * (q2 ^ 2 - y ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have P : (y ^ 2) ^ 2 ≤ q1 ^ 2 * q2 ^ 2 := by
    have := mul_le_mul m1 m2 (by positivity) (by positivity)
    nlinarith
  -- `(s₁s₂ - m²)(s₃ - m) ≥ 0`
  have B : 0 ≤ (q1 ^ 2 * q2 ^ 2 - (y ^ 2) ^ 2) * (q3 ^ 2 - y ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod0 : 0 < q1 * q2 * q3 := by positivity
  have S : q1 ^ 2 * q2 ^ 2 * q3 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hprod0.le hq 2
    nlinarith
  -- `m² (s₁ + s₂ + s₃) ≤ 2 m³ + s₁ s₂ s₃`
  have C : (y ^ 2) ^ 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) ≤ 2 * (y ^ 2) ^ 3 + 1 / 16 := by
    nlinarith [mul_nonneg (sq_nonneg y) A]
  -- `2 y⁶ + 1/16 ≤ 3 y⁵`
  have D : 2 * (y ^ 2) ^ 3 + 1 / 16 ≤ 3 * y * (y ^ 2) ^ 2 := by
    have hfac : 3 * y * (y ^ 2) ^ 2 - (2 * (y ^ 2) ^ 3 + 1 / 16) =
        (2 * y - 1) * (16 * y ^ 4 * (1 - y) + 8 * y ^ 3 + 4 * y ^ 2 + 2 * y + 1) / 16 := by
      ring
    have hpos : 0 ≤ (2 * y - 1) * (16 * y ^ 4 * (1 - y) + 8 * y ^ 3 + 4 * y ^ 2 + 2 * y + 1) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ 16 * y ^ 4 * (1 - y) := by
        apply mul_nonneg (by positivity) (by linarith)
      positivity
    linarith
  have y4 : 0 < (y ^ 2) ^ 2 := by positivity
  have E : (y ^ 2) ^ 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) ≤ (y ^ 2) ^ 2 * (3 * y) := by
    linarith
  exact le_of_mul_le_mul_left E y4

/-- For `u ≠ 0` with `‖a - u‖ ≤ 1`: `1 - (1 - ‖a‖²) / ‖u‖² ≤ 2 Re (a / u)`. -/
theorem inv_ineq (a u : ℂ) (hu : u ≠ 0) (h : ‖a - u‖ ≤ 1) :
    1 - (1 - ‖a‖ ^ 2) * (‖u‖⁻¹) ^ 2 ≤ 2 * (a * u⁻¹).re := by
  have hN : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
  have hn : ‖u‖ ^ 2 = Complex.normSq u := Complex.sq_norm u
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hN' : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  have hd : (a.re - u.re) ^ 2 + (a.im - u.im) ^ 2 ≤ 1 := by
    have h1 : ‖a - u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im] at h1
    nlinarith
  have hre : (a * u⁻¹).re = (a.re * u.re + a.im * u.im) / Complex.normSq u := by
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    field_simp
    ring
  have hinv : (‖u‖⁻¹) ^ 2 = (Complex.normSq u)⁻¹ := by
    rw [inv_pow, hn]
  rw [hre, hinv, ha]
  rw [show (1 : ℝ) - (1 - (a.re ^ 2 + a.im ^ 2)) * (Complex.normSq u)⁻¹ =
      (Complex.normSq u - (1 - (a.re ^ 2 + a.im ^ 2))) / Complex.normSq u by
    field_simp]
  rw [show 2 * ((a.re * u.re + a.im * u.im) / Complex.normSq u) =
      (2 * (a.re * u.re + a.im * u.im)) / Complex.normSq u by ring]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [hN']
  nlinarith

/-- The key statement on complex numbers. -/
theorem key (a u1 u2 u3 v1 v2 v3 : ℂ) (ha : ‖a‖ ≤ 1)
    (h1 : ‖a - u1‖ ≤ 1) (h2 : ‖a - u2‖ ≤ 1) (h3 : ‖a - u3‖ ≤ 1)
    (hP : u1 * u2 * u3 = 4 * (v1 * v2 * v3))
    (hS : 2 * (u1 * u2 + u1 * u3 + u2 * u3) = 4 * (v1 * v2 + v1 * v3 + v2 * v3)) :
    ‖v1‖ ≤ 1 ∨ ‖v2‖ ≤ 1 ∨ ‖v3‖ ≤ 1 := by
  by_contra hcon
  rw [not_or, not_or, not_le, not_le, not_le] at hcon
  obtain ⟨g1, g2, g3⟩ := hcon
  have a0 : 0 ≤ ‖a‖ := norm_nonneg a
  have nv1 : v1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have nv2 : v2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have nv3 : v3 ≠ 0 := norm_pos_iff.1 (by linarith)
  -- the product of the moduli
  have hPn : ‖u1‖ * ‖u2‖ * ‖u3‖ = 4 * (‖v1‖ * ‖v2‖ * ‖v3‖) := by
    have h := congrArg norm hP
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul] at h
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4] at h
    exact h
  have hvv : 1 < ‖v1‖ * ‖v2‖ * ‖v3‖ := by
    have : 1 < ‖v1‖ * ‖v2‖ := by nlinarith
    nlinarith
  have hbig : 4 < ‖u1‖ * ‖u2‖ * ‖u3‖ := by linarith
  have b1 : ‖u1‖ ≤ 1 + ‖a‖ := by
    have h := norm_sub_le a (a - u1)
    rw [sub_sub_cancel] at h
    linarith
  have b2 : ‖u2‖ ≤ 1 + ‖a‖ := by
    have h := norm_sub_le a (a - u2)
    rw [sub_sub_cancel] at h
    linarith
  have b3 : ‖u3‖ ≤ 1 + ‖a‖ := by
    have h := norm_sub_le a (a - u3)
    rw [sub_sub_cancel] at h
    linarith
  have r1 : 0 < ‖u1‖ := by
    rcases (norm_nonneg u1).lt_or_eq with h | h
    · exact h
    · rw [← h] at hbig; simp at hbig; linarith
  have r2 : 0 < ‖u2‖ := by
    rcases (norm_nonneg u2).lt_or_eq with h | h
    · exact h
    · rw [← h] at hbig; simp at hbig; linarith
  have r3 : 0 < ‖u3‖ := by
    rcases (norm_nonneg u3).lt_or_eq with h | h
    · exact h
    · rw [← h] at hbig; simp at hbig; linarith
  have nu1 : u1 ≠ 0 := norm_pos_iff.1 r1
  have nu2 : u2 ≠ 0 := norm_pos_iff.1 r2
  have nu3 : u3 ≠ 0 := norm_pos_iff.1 r3
  -- `‖a‖ > 0`
  have apos : 0 < ‖a‖ := by
    rcases a0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at b1 b2 b3
      have : ‖u1‖ * ‖u2‖ ≤ 1 := by nlinarith
      nlinarith
  -- the real lemma, with `y = 1 / (1 + ‖a‖)` and `q_k = 1 / ‖u_k‖`
  set y : ℝ := (1 + ‖a‖)⁻¹ with hy
  have xpos : 0 < 1 + ‖a‖ := by linarith
  have ypos : 0 < y := inv_pos.2 xpos
  have hyx : y * (1 + ‖a‖) = 1 := inv_mul_cancel₀ xpos.ne'
  have hy1 : y ≤ 1 := by nlinarith
  have hy2 : 1 / 2 ≤ y := by nlinarith
  have q1 : y ≤ ‖u1‖⁻¹ := inv_anti₀ r1 b1
  have q2 : y ≤ ‖u2‖⁻¹ := inv_anti₀ r2 b2
  have q3 : y ≤ ‖u3‖⁻¹ := inv_anti₀ r3 b3
  have hq : ‖u1‖⁻¹ * ‖u2‖⁻¹ * ‖u3‖⁻¹ ≤ 1 / 4 := by
    rw [← mul_inv, ← mul_inv, one_div]
    exact inv_anti₀ (by norm_num) hbig.le
  have hR := real_key y ‖u1‖⁻¹ ‖u2‖⁻¹ ‖u3‖⁻¹ hy2 hy1 q1 q2 q3 hq
  -- the three inequalities
  have i1 := inv_ineq a u1 nu1 h1
  have i2 := inv_ineq a u2 nu2 h2
  have i3 := inv_ineq a u3 nu3 h3
  have hsum : 3 * ‖a‖ ≤ 2 * (a * (u1⁻¹ + u2⁻¹ + u3⁻¹)).re := by
    have e : (a * (u1⁻¹ + u2⁻¹ + u3⁻¹)).re =
        (a * u1⁻¹).re + (a * u2⁻¹).re + (a * u3⁻¹).re := by
      rw [mul_add, mul_add, Complex.add_re, Complex.add_re]
    rw [e]
    have c0 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
    have c1 : (1 - ‖a‖ ^ 2) * ((‖u1‖⁻¹) ^ 2 + (‖u2‖⁻¹) ^ 2 + (‖u3‖⁻¹) ^ 2) ≤
        (1 - ‖a‖ ^ 2) * (3 * y) := mul_le_mul_of_nonneg_left hR c0
    have c2 : (1 - ‖a‖ ^ 2) * (3 * y) = 3 * (1 - ‖a‖) := by
      have : (1 - ‖a‖ ^ 2) * y = 1 - ‖a‖ := by
        have : (1 - ‖a‖ ^ 2) * y = (1 - ‖a‖) * (y * (1 + ‖a‖)) := by ring
        rw [this, hyx, mul_one]
      linarith
    nlinarith
  -- `2 Σ 1/u = Σ 1/v`
  have hrel : 2 * (u1⁻¹ + u2⁻¹ + u3⁻¹) = v1⁻¹ + v2⁻¹ + v3⁻¹ := by
    have hU : u1 * u2 * u3 ≠ 0 := mul_ne_zero (mul_ne_zero nu1 nu2) nu3
    have eu : (u1⁻¹ + u2⁻¹ + u3⁻¹) * (u1 * u2 * u3) = u1 * u2 + u1 * u3 + u2 * u3 := by
      field_simp
      ring
    have ev : (v1⁻¹ + v2⁻¹ + v3⁻¹) * (v1 * v2 * v3) = v1 * v2 + v1 * v3 + v2 * v3 := by
      field_simp
      ring
    apply mul_right_cancel₀ hU
    rw [mul_assoc, eu]
    have : (v1⁻¹ + v2⁻¹ + v3⁻¹) * (u1 * u2 * u3) =
        4 * ((v1⁻¹ + v2⁻¹ + v3⁻¹) * (v1 * v2 * v3)) := by
      rw [hP]
      ring
    rw [this, ev]
    exact hS
  -- the modulus of `Σ 1/v` is `< 3`
  have hV : ‖v1⁻¹ + v2⁻¹ + v3⁻¹‖ < 3 := by
    have t1 : ‖v1⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ g1
    have t2 : ‖v2⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ g2
    have t3 : ‖v3⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ g3
    have := norm_add₃_le (a := v1⁻¹) (b := v2⁻¹) (c := v3⁻¹)
    linarith
  have hfin : 2 * (a * (u1⁻¹ + u2⁻¹ + u3⁻¹)).re ≤ ‖a‖ * ‖v1⁻¹ + v2⁻¹ + v3⁻¹‖ := by
    have e : (2 : ℝ) * (a * (u1⁻¹ + u2⁻¹ + u3⁻¹)).re = (a * (v1⁻¹ + v2⁻¹ + v3⁻¹)).re := by
      rw [← hrel]
      simp
      ring
    rw [e, ← norm_mul]
    exact Complex.re_le_norm _
  nlinarith

/-- The relations between the roots of the quartic and of its derivative. -/
theorem rels (l d a z1 z2 z3 ζ1 ζ2 ζ3 : ℂ)
    (h : derivative (C l * ((X - C a) * ((X - C z1) * ((X - C z2) * (X - C z3))))) =
      C d * ((X - C ζ1) * ((X - C ζ2) * (X - C ζ3)))) :
    d = 4 * l ∧
    l * ((a - z1) * (a - z2) * (a - z3)) = d * ((a - ζ1) * (a - ζ2) * (a - ζ3)) ∧
    2 * l * ((a - z1) * (a - z2) + (a - z1) * (a - z3) + (a - z2) * (a - z3)) =
      d * ((a - ζ1) * (a - ζ2) + (a - ζ1) * (a - ζ3) + (a - ζ2) * (a - ζ3)) := by
  have e1 := congrArg (fun q : ℂ[X] => eval a q) h
  have e2 := congrArg (fun q : ℂ[X] => eval a (derivative q)) h
  have e4 := congrArg (fun q : ℂ[X] => eval a (derivative (derivative (derivative q)))) h
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_zero, zero_mul, zero_add, one_mul, mul_one, sub_self,
    mul_zero, add_zero, derivative_add, derivative_one, eval_one] at e1 e2 e4
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-1 / 6 : ℂ) * e4
  · linear_combination e1
  · linear_combination e2

end Sendov4Aux

open Sendov4Aux in
theorem solution (p : Polynomial ℂ) (hdeg : p.natDegree = 4)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (z₀ : ℂ) (hz₀ : p.IsRoot z₀) :
    ∃ w : ℂ, p.derivative.IsRoot w ∧ ‖w - z₀‖ ≤ 1 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hsplit := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = 4 := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hmem : z₀ ∈ p.roots := (mem_roots hp0).2 hz₀
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hmem
  have hm3 : Multiset.card m = 3 := by
    rw [hm, Multiset.card_cons] at hcard
    omega
  obtain ⟨z1, z2, z3, rfl⟩ := Multiset.card_eq_three.1 hm3
  have hz1 : ‖z1‖ ≤ 1 := by
    apply hroots
    apply (mem_roots hp0).1
    rw [hm]
    simp
  have hz2 : ‖z2‖ ≤ 1 := by
    apply hroots
    apply (mem_roots hp0).1
    rw [hm]
    simp
  have hz3 : ‖z3‖ ≤ 1 := by
    apply hroots
    apply (mem_roots hp0).1
    rw [hm]
    simp
  have ha : ‖z₀‖ ≤ 1 := hroots z₀ hz₀
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  obtain ⟨l, hl0, hpeq⟩ : ∃ l : ℂ, l ≠ 0 ∧
      p = C l * ((X - C z₀) * ((X - C z1) * ((X - C z2) * (X - C z3)))) := by
    refine ⟨p.leadingCoeff, hl, ?_⟩
    have h := hsplit.eq_prod_roots
    rw [hm] at h
    simpa using h
  -- the derivative
  have hd0 : p.derivative ≠ 0 := by
    intro h0
    have := natDegree_derivative p
    rw [h0, hdeg] at this
    simp at this
  have hdsplit := IsAlgClosed.splits p.derivative
  have hdcard : Multiset.card p.derivative.roots = 3 := by
    rw [← hdsplit.natDegree_eq_card_roots, natDegree_derivative, hdeg]
  obtain ⟨ζ1, ζ2, ζ3, hζ⟩ := Multiset.card_eq_three.1 hdcard
  have hdeq : p.derivative =
      C p.derivative.leadingCoeff * ((X - C ζ1) * ((X - C ζ2) * (X - C ζ3))) := by
    have h := hdsplit.eq_prod_roots
    rw [hζ] at h
    simpa using h
  have hroot : ∀ ζ : ℂ, ζ ∈ p.derivative.roots → p.derivative.IsRoot ζ := fun ζ hζm =>
    (mem_roots hd0).1 hζm
  have hD := hdeq
  rw [hpeq] at hD
  -- `hD` still mentions `p` through the leading coefficient of the derivative
  obtain ⟨hd4, hR1, hR2⟩ := rels l _ z₀ z1 z2 z3 ζ1 ζ2 ζ3 hD
  have hP : (z₀ - z1) * (z₀ - z2) * (z₀ - z3) = 4 * ((z₀ - ζ1) * (z₀ - ζ2) * (z₀ - ζ3)) := by
    rw [hd4] at hR1
    apply mul_left_cancel₀ hl0
    linear_combination hR1
  have hS : 2 * ((z₀ - z1) * (z₀ - z2) + (z₀ - z1) * (z₀ - z3) + (z₀ - z2) * (z₀ - z3)) =
      4 * ((z₀ - ζ1) * (z₀ - ζ2) + (z₀ - ζ1) * (z₀ - ζ3) + (z₀ - ζ2) * (z₀ - ζ3)) := by
    rw [hd4] at hR2
    apply mul_left_cancel₀ hl0
    linear_combination hR2
  have k1 : ‖z₀ - (z₀ - z1)‖ ≤ 1 := by rwa [sub_sub_cancel]
  have k2 : ‖z₀ - (z₀ - z2)‖ ≤ 1 := by rwa [sub_sub_cancel]
  have k3 : ‖z₀ - (z₀ - z3)‖ ≤ 1 := by rwa [sub_sub_cancel]
  rcases key z₀ (z₀ - z1) (z₀ - z2) (z₀ - z3) (z₀ - ζ1) (z₀ - ζ2) (z₀ - ζ3) ha k1 k2 k3 hP hS
    with h | h | h
  · exact ⟨ζ1, hroot ζ1 (by rw [hζ]; simp), by rwa [norm_sub_rev]⟩
  · exact ⟨ζ2, hroot ζ2 (by rw [hζ]; simp), by rwa [norm_sub_rev]⟩
  · exact ⟨ζ3, hroot ζ3 (by rw [hζ]; simp), by rwa [norm_sub_rev]⟩
