-- Prove2me | solution 1 for GMCPBandit.Regret.glm_loss_taylor_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:57:49.773197+00:00
-- url     : https://prove2.me/submissions/2cba1f35-bf51-4987-aefe-3eea10eddbe7

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
namespace GMCPBandit.Regret

lemma glm_dot_affine {d : ℕ} (x βs u : Fin d → ℝ) (τ : ℝ) :
    x ⬝ᵥ (βs + τ • u) = x ⬝ᵥ βs + τ * (x ⬝ᵥ u) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma glm_grad_dot {d n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (u : Fin d → ℝ) :
    (fun i => (∑ j, c j * x j i) / n) ⬝ᵥ u = (∑ j, c j * (x j ⬝ᵥ u)) / n := by
  unfold dotProduct
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d n : ℕ} (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η))
    (D : Fin n → (Fin d → ℝ) × ℝ) (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax)
    (βs u : Fin d → ℝ) (m : ℝ)
    (hQ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, m ≤
      (∑ j, iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ (βs + τ • u)) *
        ((D j).1 ⬝ᵥ u) ^ 2) / n) :
    m / 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ (βs + u))) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n -
      (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ βs) * (D j).1 i) / n)
        ⬝ᵥ u := by
  rw [glm_grad_dot (fun j => (D j).1)]
  set F : Fin n → ℝ → ℝ := fun j η => negLogDens g (D j).2 η with hFdef
  have hsm : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j) := fun j => hF _ (hD j)
  have hd1 : ∀ j, Differentiable ℝ (F j) := fun j => (hsm j).differentiable (by simp)
  have hd2 : ∀ j, Differentiable ℝ (deriv (F j)) := fun j =>
    ((hsm j).iterate_deriv 1).differentiable (by simp)
  set a : Fin n → ℝ := fun j => (D j).1 ⬝ᵥ βs
  set b : Fin n → ℝ := fun j => (D j).1 ⬝ᵥ u
  have haff : ∀ j τ, (D j).1 ⬝ᵥ (βs + τ • u) = a j + τ * b j := fun j τ =>
    glm_dot_affine _ _ _ τ
  set ψ : ℝ → ℝ := fun τ => (∑ j, F j (a j + τ * b j)) / n - m * τ ^ 2 / 2 with hψ
  set ψ1 : ℝ → ℝ := fun τ => (∑ j, deriv (F j) (a j + τ * b j) * b j) / n - m * τ with hψ1
  set ψ2 : ℝ → ℝ := fun τ => (∑ j, deriv (deriv (F j)) (a j + τ * b j) * b j * b j) / n - m
    with hψ2
  have hlin : ∀ j τ, HasDerivAt (fun τ : ℝ => a j + τ * b j) (b j) τ := by
    intro j τ
    simpa using ((hasDerivAt_id τ).mul_const (b j)).const_add (a j)
  have hψd : ∀ τ, HasDerivAt ψ (ψ1 τ) τ := by
    intro τ
    have hs : HasDerivAt (fun τ => ∑ j, F j (a j + τ * b j))
        (∑ j, deriv (F j) (a j + τ * b j) * b j) τ := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((hd1 j) (a j + τ * b j)).hasDerivAt.comp τ (hlin j τ))
      simpa using this
    have hq : HasDerivAt (fun τ : ℝ => m * τ ^ 2 / 2) (m * τ) τ := by
      have := ((hasDerivAt_pow 2 τ).const_mul m).div_const 2
      exact this.congr_deriv (by rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    exact (hs.div_const _).sub hq
  have hψ1d : ∀ τ, HasDerivAt ψ1 (ψ2 τ) τ := by
    intro τ
    have hs : HasDerivAt (fun τ => ∑ j, deriv (F j) (a j + τ * b j) * b j)
        (∑ j, deriv (deriv (F j)) (a j + τ * b j) * b j * b j) τ := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (((hd2 j) (a j + τ * b j)).hasDerivAt.comp τ (hlin j τ)).mul_const (b j))
      simpa using this
    have hq : HasDerivAt (fun τ : ℝ => m * τ) m τ := by
      simpa using (hasDerivAt_id τ).const_mul m
    exact (hs.div_const _).sub hq
  have hderiv : deriv ψ = ψ1 := funext fun τ => (hψd τ).deriv
  have hderiv2 : deriv (deriv ψ) = ψ2 := by
    rw [hderiv]; exact funext fun τ => (hψ1d τ).deriv
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun τ _ => (hψd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hψd τ).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [hderiv]; exact fun τ _ => (hψ1d τ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
      have := hQ τ hτ'
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      rw [hderiv2]
      simp only [hψ2, sub_nonneg]
      convert this using 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [haff, iteratedDeriv_succ, iteratedDeriv_one]
      ring
  have hsl := hconv.deriv_le_slope (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_lt_one (hψd 0).differentiableAt
  rw [hderiv, slope_def_field] at hsl
  simp only [hψ, hψ1] at hsl
  simp only [zero_mul, add_zero, one_mul, mul_zero, sub_zero, div_one] at hsl
  have e1 : ∀ j, (D j).1 ⬝ᵥ (βs + u) = a j + b j := by
    intro j; simp only [a, b, dotProduct_add]
  simp only [e1]
  have : (∑ j, deriv (F j) (a j) * b j) / n ≤
      (∑ j, F j (a j + b j)) / n - m * 1 ^ 2 / 2 - (∑ j, F j (a j)) / n := by
    simpa using hsl
  simp only [F] at this ⊢
  linarith
