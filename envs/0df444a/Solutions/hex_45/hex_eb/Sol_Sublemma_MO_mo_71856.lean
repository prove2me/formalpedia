-- Prove2me | solution 1 for Sublemma.MO.mo_71856
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:59.117306+00:00
-- url     : https://prove2.me/submissions/84dd8d88-4efb-4eea-85d4-ac9fffd0c67c

import Mathlib

set_option autoImplicit false

namespace OMA.P71856

open Real

lemma zeta_hasProd (n : ℕ) (hn : 2 ≤ n) :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℂ) ^ n)⁻¹)⁻¹) (riemannZeta n) := by
  have hs : 1 < ((n : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast hn
  have := riemannZeta_eulerProduct_hasProd hs
  convert this using 1
  funext p
  rw [Complex.cpow_neg, Complex.cpow_natCast]

lemma zeta_six : riemannZeta (6 : ℕ) = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  have e : ((2 * (3 : ℕ) : ℕ) : ℂ) = ((6 : ℕ) : ℂ) := by norm_num
  push_cast at h ⊢
  rw [show (2 : ℂ) * 3 = 6 by norm_num] at h
  rw [h]
  simp only [Nat.reduceMul] at *
  rw [hb]
  norm_num [Nat.factorial]
  ring

lemma key (p : Nat.Primes) :
    (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) * (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹ =
      (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹ := by
  have hp : 1 < (p : ℕ) := p.2.one_lt
  have hx0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have h1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) = 1 := by linear_combination h
    have : (p : ℕ) = 1 := by exact_mod_cast this
    omega
  have h1' : (p : ℂ) + 1 ≠ 0 := by
    intro h
    have : (p : ℂ) + 1 = ((p + 1 : ℕ) : ℂ) := by push_cast; ring
    have : ((p + 1 : ℕ) : ℂ) = 0 := by rw [← this]; exact h
    have : (p + 1 : ℕ) = 0 := by exact_mod_cast this
    omega
  have h2 : (p : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (p : ℂ) ^ 2 - 1 = ((p : ℂ) - 1) * ((p : ℂ) + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h1'
  have h3 : (p : ℂ) ^ 3 - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ 3 = ((p ^ 3 : ℕ) : ℂ) := by push_cast; ring
    have h' : ((p ^ 3 : ℕ) : ℂ) = 1 := by rw [← this]; linear_combination h
    have : (p : ℕ) ^ 3 = 1 := by exact_mod_cast h'
    have : 1 < (p : ℕ) ^ 3 := Nat.one_lt_pow (by norm_num) hp
    omega
  have h6 : (p : ℂ) ^ 6 - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ 6 = ((p ^ 6 : ℕ) : ℂ) := by push_cast; ring
    have h' : ((p ^ 6 : ℕ) : ℂ) = 1 := by rw [← this]; linear_combination h
    have : (p : ℕ) ^ 6 = 1 := by exact_mod_cast h'
    have : 1 < (p : ℕ) ^ 6 := Nat.one_lt_pow (by norm_num) hp
    omega
  have h4 : (p : ℂ) - (p : ℂ) ^ 2 ≠ 0 := by
    have : (p : ℂ) - (p : ℂ) ^ 2 = -((p : ℂ) * ((p : ℂ) - 1)) := by ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero hx0 h1)
  have h1b : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have e2 : 1 - ((p : ℂ) ^ 2)⁻¹ = ((p : ℂ) ^ 2 - 1) / (p : ℂ) ^ 2 := by field_simp
  have e3 : 1 - ((p : ℂ) ^ 3)⁻¹ = ((p : ℂ) ^ 3 - 1) / (p : ℂ) ^ 3 := by field_simp
  have e6 : 1 - ((p : ℂ) ^ 6)⁻¹ = ((p : ℂ) ^ 6 - 1) / (p : ℂ) ^ 6 := by field_simp
  have e4 : 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) = ((p : ℂ) - (p : ℂ) ^ 2 - 1) / ((p : ℂ) - (p : ℂ) ^ 2) := by
    field_simp
  rw [e2, e3, e6, e4, inv_div, inv_div, inv_div]
  field_simp
  ring

lemma norm_bound (p : Nat.Primes) :
    ‖(-(1 / ((p : ℂ) - (p : ℂ) ^ 2)) : ℂ)‖ ≤ 2 * ((p : ℝ) ^ (-2 : ℝ)) := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have e : ((p : ℂ) - (p : ℂ) ^ 2) = (((p : ℝ) - (p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_neg, norm_div, norm_one, e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by nlinarith), Real.rpow_neg (by linarith), Real.rpow_two]
  have hq : 0 < (p : ℝ) := by linarith
  have h1 : 0 < -((p : ℝ) - (p : ℝ) ^ 2) := by nlinarith
  rw [show 2 * ((p : ℝ) ^ 2)⁻¹ = 2 / (p : ℝ) ^ 2 by ring,
    div_le_div_iff₀ h1 (by positivity)]
  nlinarith

lemma summable_norm :
    Summable (fun p : Nat.Primes => ‖(-(1 / ((p : ℂ) - (p : ℂ) ^ 2)) : ℂ)‖) := by
  have hs : Summable (fun p : Nat.Primes => 2 * ((p : ℝ) ^ (-2 : ℝ))) :=
    (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) norm_bound hs

lemma multipliable_T :
    Multipliable (fun p : Nat.Primes => (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))) := by
  have := multipliable_one_add_of_summable summable_norm
  simpa [sub_eq_add_neg] using this

end OMA.P71856

open OMA.P71856 in
theorem solution : riemannZeta 3 =
    (2 * (Real.pi : ℂ) ^ 4 / 315) *
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) := by
  have h2 := zeta_hasProd 2 le_rfl
  have h3 := zeta_hasProd 3 (by norm_num)
  have h6 := zeta_hasProd 6 (by norm_num)
  have hT := multipliable_T.hasProd
  have hprod := hT.mul h6
  have hab := h2.mul h3
  have hfun : (fun p : Nat.Primes => (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) *
      (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹) =
      fun p : Nat.Primes => (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹ :=
    funext key
  rw [hfun] at hprod
  have huniq := hprod.unique hab
  rw [zeta_six] at huniq
  have hz2 : riemannZeta ((2 : ℕ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
    have := riemannZeta_two
    simpa using this
  rw [hz2] at huniq
  have hz3 : riemannZeta ((3 : ℕ) : ℂ) = riemannZeta 3 := by norm_num
  rw [hz3] at huniq
  set P := ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) with hP
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact pow_ne_zero 2 this
  have h' : (Real.pi : ℂ) ^ 2 * (315 * riemannZeta 3 - 2 * (Real.pi : ℂ) ^ 4 * P) = 0 := by
    linear_combination (-1890 : ℂ) * huniq
  have := (mul_eq_zero.1 h').resolve_left hπ
  linear_combination (1 / 315 : ℂ) * this
