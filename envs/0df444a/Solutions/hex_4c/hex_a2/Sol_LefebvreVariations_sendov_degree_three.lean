-- Prove2me | solution 1 for LefebvreVariations.sendov_degree_three
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-30T11:42:44.561718+00:00
-- url     : https://prove2.me/submissions/3bd8393c-3624-4f4a-9cff-f4bf4d7dd34b

import Mathlib

set_option autoImplicit false

open Polynomial

namespace SendovAux

/-- For `‖x‖ ≤ 1`: `3 ‖4 - 2x‖ ≥ 4 + 2 ‖3 - 2x‖`. -/
theorem aux (x : ℂ) (hx : ‖x‖ ≤ 1) : 4 + 2 * ‖3 - 2 * x‖ ≤ 3 * ‖4 - 2 * x‖ := by
  have hx2 : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm x
    rw [Complex.normSq_apply] at h
    have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    nlinarith
  have hm : ‖3 - 2 * x‖ ^ 2 = (3 - 2 * x.re) ^ 2 + (2 * x.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hn : ‖4 - 2 * x‖ ^ 2 = (4 - 2 * x.re) ^ 2 + (2 * x.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hm0 : 0 ≤ ‖3 - 2 * x‖ := norm_nonneg _
  have hn0 : 0 ≤ ‖4 - 2 * x‖ := norm_nonneg _
  -- `9 n² ≥ 12 m² + 24 ≥ (4 + 2m)²`
  have hsq : (4 + 2 * ‖3 - 2 * x‖) ^ 2 ≤ (3 * ‖4 - 2 * x‖) ^ 2 := by
    nlinarith [sq_nonneg (‖3 - 2 * x‖ - 1)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- The key inequality on the bidisc. -/
theorem star (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    1 ≤ ‖3 - 3 / 2 * (x + y) + x * y‖ := by
  have e : 3 - 3 / 2 * (x + y) + x * y = (3 * (4 - 2 * x) - 2 * (3 - 2 * x) * y) / 4 := by
    ring
  have h1 : ‖3 * (4 - 2 * x)‖ = 3 * ‖4 - 2 * x‖ := by
    rw [norm_mul]
    norm_num
  have h2 : ‖2 * (3 - 2 * x) * y‖ ≤ 2 * ‖3 - 2 * x‖ := by
    rw [norm_mul, norm_mul]
    have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h3]
    calc 2 * ‖3 - 2 * x‖ * ‖y‖ ≤ 2 * ‖3 - 2 * x‖ * 1 :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 2 * ‖3 - 2 * x‖ := mul_one _
  have h4 := norm_sub_norm_le (3 * (4 - 2 * x)) (2 * (3 - 2 * x) * y)
  have h5 := aux x hx
  rw [e, norm_div]
  have h6 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h6, le_div_iff₀ (by norm_num)]
  linarith

/-- If the two relative critical points both have modulus `> 1`, the product of the two other
roots has modulus `> 1`. -/
theorem key (a z1 z2 ζ1 ζ2 : ℂ) (ha : ‖a‖ ≤ 1) (h1 : ‖z1‖ ≤ 1) (h2 : ‖z2‖ ≤ 1)
    (hs : ζ1 + ζ2 = 2 / 3 * ((z1 - a) + (z2 - a)))
    (hp : ζ1 * ζ2 = (z1 - a) * (z2 - a) / 3) : ‖ζ1‖ ≤ 1 ∨ ‖ζ2‖ ≤ 1 := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨g1, g2⟩ := hcon
  have n1 : ζ1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have n2 : ζ2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hx : ‖-a / ζ1‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (by linarith)]
    linarith
  have hy : ‖-a / ζ2‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (by linarith)]
    linarith
  have r : ζ1 * ζ2 * (3 - 3 / 2 * (-a / ζ1 + -a / ζ2) + (-a / ζ1) * (-a / ζ2)) =
      3 * (ζ1 * ζ2) + 3 / 2 * a * (ζ1 + ζ2) + a ^ 2 := by
    field_simp
    ring
  have e : z1 * z2 = ζ1 * ζ2 * (3 - 3 / 2 * (-a / ζ1 + -a / ζ2) + (-a / ζ1) * (-a / ζ2)) := by
    rw [r]
    linear_combination (-3) * hp + (-(3 / 2) * a) * hs
  have hst := star (-a / ζ1) (-a / ζ2) hx hy
  have hn := congrArg norm e
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hprod : ‖z1‖ * ‖z2‖ ≤ 1 := mul_le_one₀ h1 (norm_nonneg _) h2
  have hbig : 1 < ‖ζ1‖ * ‖ζ2‖ := by nlinarith
  have hge : ‖ζ1‖ * ‖ζ2‖ ≤
      ‖ζ1‖ * ‖ζ2‖ * ‖3 - 3 / 2 * (-a / ζ1 + -a / ζ2) + (-a / ζ1) * (-a / ζ2)‖ :=
    le_mul_of_one_le_right (by positivity) hst
  linarith

/-- The derivative of the cubic at `a + ζ`. -/
theorem droot (l a z1 z2 ζ : ℂ)
    (hQ : 3 * (ζ * ζ) + (-2 * ((z1 - a) + (z2 - a))) * ζ + (z1 - a) * (z2 - a) = 0) :
    (derivative (C l * ((X - C a) * ((X - C z1) * (X - C z2))))).IsRoot (a + ζ) := by
  rw [IsRoot.def]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_zero, zero_mul, zero_add, one_mul, mul_one]
  linear_combination l * hQ

end SendovAux

open SendovAux in
theorem solution (p : Polynomial ℂ) (hdeg : p.natDegree = 3)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (z₀ : ℂ) (hz₀ : p.IsRoot z₀) :
    ∃ w : ℂ, p.derivative.IsRoot w ∧ ‖w - z₀‖ ≤ 1 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hsplit := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = 3 := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hmem : z₀ ∈ p.roots := (mem_roots hp0).2 hz₀
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hmem
  have hm2 : Multiset.card m = 2 := by
    rw [hm, Multiset.card_cons] at hcard
    omega
  obtain ⟨z1, z2, rfl⟩ := Multiset.card_eq_two.1 hm2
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
  have ha : ‖z₀‖ ≤ 1 := hroots z₀ hz₀
  have hpeq : p = C p.leadingCoeff * ((X - C z₀) * ((X - C z1) * (X - C z2))) := by
    have h := hsplit.eq_prod_roots
    rw [hm] at h
    simpa using h
  -- the two relative critical points
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
    (discrim (3 : ℂ) (-2 * ((z1 - z₀) + (z2 - z₀))) ((z1 - z₀) * (z2 - z₀)))
  obtain ⟨ζ1, hζ1⟩ := exists_quadratic_eq_zero (by norm_num : (3 : ℂ) ≠ 0) ⟨s, hs⟩
  set ζ2 : ℂ := 2 / 3 * ((z1 - z₀) + (z2 - z₀)) - ζ1 with hζ2def
  have hsum : ζ1 + ζ2 = 2 / 3 * ((z1 - z₀) + (z2 - z₀)) := by
    rw [hζ2def]
    ring
  have hprod : ζ1 * ζ2 = (z1 - z₀) * (z2 - z₀) / 3 := by
    rw [hζ2def]
    linear_combination (-1 / 3 : ℂ) * hζ1
  have hζ2 : 3 * (ζ2 * ζ2) + (-2 * ((z1 - z₀) + (z2 - z₀))) * ζ2 + (z1 - z₀) * (z2 - z₀) = 0 := by
    rw [hζ2def]
    linear_combination hζ1
  have hd : ∀ ζ : ℂ,
      3 * (ζ * ζ) + (-2 * ((z1 - z₀) + (z2 - z₀))) * ζ + (z1 - z₀) * (z2 - z₀) = 0 →
        p.derivative.IsRoot (z₀ + ζ) := by
    intro ζ hQ
    rw [hpeq]
    exact droot _ z₀ z1 z2 ζ hQ
  rcases key z₀ z1 z2 ζ1 ζ2 ha hz1 hz2 hsum hprod with h | h
  · exact ⟨z₀ + ζ1, hd ζ1 hζ1, by rwa [add_sub_cancel_left]⟩
  · exact ⟨z₀ + ζ2, hd ζ2 hζ2, by rwa [add_sub_cancel_left]⟩


