-- Prove2me | solution 1 for BlockchainMarketPower.f_strictConcaveOn
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:33:36.126738+00:00
-- url     : https://prove2.me/submissions/2caea8f7-8c0e-4fc0-81f4-8a8171ff19a7

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

open BlockchainMarketPower

theorem solution (P γ' : ℝ) (hγ₀ : 0 < γ') (hγ₁ : γ' < 1) (hP₀ : 0 < P) (hP₁ : P ≤ 1) :
    (∀ Ψ : ℝ, deriv (deriv (fun ψ => f P ψ γ')) Ψ =
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P)) ∧
      (∀ Ψ ∈ Set.Icc 0 P,
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4) ∧
      -1 + 3 * γ' / 4 < 0 ∧
      StrictConcaveOn ℝ (Set.Icc 0 P) (fun Ψ => f P Ψ γ') := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun ψ => f P ψ γ')
      (-P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x) x := by
    intro x
    have h : (fun ψ => f P ψ γ') = fun ψ => 1 / 2 * (P - ψ) * ψ - γ' / 8 * (P - ψ) ^ 2 * ψ * (1 - ψ) :=
      rfl
    rw [h]
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).mul ((hasDerivAt_const x P).sub (hasDerivAt_id x))).mul
      (hasDerivAt_id x)).sub ((((hasDerivAt_const x (γ' / 8)).mul
        (((hasDerivAt_const x P).sub (hasDerivAt_id x)).pow 2)).mul (hasDerivAt_id x)).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    push_cast
    ring
  have hd1 : deriv (fun ψ => f P ψ γ') = fun x =>
      -P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x := by
    funext x; exact (h1 x).deriv
  have h2 : ∀ x : ℝ, deriv (deriv (fun ψ => f P ψ γ')) x =
      -1 + γ' / 4 * (6 * x ^ 2 - (6 * P + 3) * x + (P + 2) * P) := by
    intro x
    rw [hd1]
    have := ((((hasDerivAt_pow 3 x).const_mul (γ' / 2)).const_add (-P ^ 2 * γ' / 8 + P / 2)).add
      ((hasDerivAt_pow 2 x).const_mul (-3 * P * γ' / 4 - 3 * γ' / 8))).add
      ((hasDerivAt_id' x).const_mul (P ^ 2 * γ' / 4 + P * γ' / 2 - 1))
    refine this.deriv.trans ?_
    push_cast
    ring
  have hb : ∀ Ψ ∈ Set.Icc 0 P,
      -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4 := by
    rintro Ψ ⟨h0, hP⟩
    have hq : 6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P ≤ 3 := by nlinarith
    nlinarith
  have hneg : -1 + 3 * γ' / 4 < 0 := by linarith
  refine ⟨h2, hb, hneg, ?_⟩
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 P)
  · exact (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h2 x]
    linarith [hb x (Set.Ioo_subset_Icc_self hx)]
