-- Prove2me | solution 1 for SymBoolFunc.bernstein_walsh
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:52.221659+00:00
-- url     : https://prove2.me/submissions/7480eaf9-3975-430b-8939-f2fdc7077f71

import Mathlib

section

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

/-- The maximum modulus principle for a polynomial on a closed disk. -/
theorem polynomial_norm_le_of_sphere (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) :
    ‖p.eval z‖ ≤ B := by
  have hd : DiffContOnCl ℂ (fun w ↦ p.eval w) (ball z₀ ρ) :=
    (p.differentiable).diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball z₀ hρ.ne'] at hw
    exact hB w (by simpa [dist_eq_norm] using hw)
  · rw [closure_ball z₀ hρ.ne']
    simpa [dist_eq_norm] using hz

/-- The Bernstein–Walsh lemma for a disk: a polynomial of degree at most `D` bounded by `Γ` on
`|z - z₀| = ρ` satisfies `|p(z)| ≤ Γ (|z - z₀|/ρ)^D` for `|z - z₀| ≥ ρ`. -/
theorem bernstein_walsh__sol (p : ℂ[X]) {D : ℕ} (hD : p.natDegree ≤ D) (z₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) {Γ : ℝ} (hΓ : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ Γ) {z : ℂ}
    (hz : ρ ≤ ‖z - z₀‖) : ‖p.eval z‖ ≤ Γ * (‖z - z₀‖ / ρ) ^ D := by
  set f := p.comp (C z₀ + C (ρ : ℂ) * X) with hf
  have hfdeg : f.natDegree ≤ D := by
    refine (natDegree_comp_le).trans ?_
    have : (C z₀ + C (ρ : ℂ) * X).natDegree ≤ 1 := by compute_degree
    nlinarith
  have hfe : ∀ x : ℂ, f.eval x = p.eval (z₀ + ρ * x) := by
    intro x; simp [hf, eval_comp]
  have hrefl : ∀ x : ℂ, x ≠ 0 → (reflect D f).eval x⁻¹ * x ^ D = f.eval x := by
    intro x hx
    let _ := invertibleOfNonzero hx
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) x D f hfdeg
    simpa [invOf_eq_inv] using this
  -- the reflected polynomial is bounded by `Γ` on the closed unit disk
  have hunit : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(reflect D f).eval w‖ ≤ Γ := by
    intro w hw
    apply polynomial_norm_le_of_sphere _ 0 one_pos _ (by simpa using hw)
    intro v hv
    rw [sub_zero] at hv
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    have h1 := hrefl v⁻¹ (inv_ne_zero hv0)
    rw [inv_inv, hfe] at h1
    have h2 : ‖(reflect D f).eval v‖ = ‖p.eval (z₀ + ρ * v⁻¹)‖ := by
      rw [← h1, norm_mul, norm_pow, norm_inv, hv, inv_one, one_pow, mul_one]
    rw [h2]
    apply hΓ
    rw [add_sub_cancel_left, norm_mul, norm_inv, hv, inv_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  set x := (z - z₀) / ρ with hx
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hxn : ‖x‖ = ‖z - z₀‖ / ρ := by
    rw [hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hx1 : 1 ≤ ‖x‖ := by rw [hxn, le_div_iff₀ hρ]; linarith
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx1; norm_num at hx1
  have hzx : z = z₀ + ρ * x := by rw [hx]; field_simp; ring
  have hΓ0 : 0 ≤ Γ := (norm_nonneg _).trans (hunit 0 (by simp))
  have hpz : p.eval z = (reflect D f).eval x⁻¹ * x ^ D := by rw [hrefl x hx0, hfe, ← hzx]
  rw [hpz, norm_mul, norm_pow, hxn]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply hunit
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hx1

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.bernstein_walsh__sol := @SymBoolFunc.bernstein_walsh__sol
