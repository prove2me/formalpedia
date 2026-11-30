-- Prove2me | solution 1 for LefebvreVariations.chebyshev_extremal_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T20:14:54.00498+00:00
-- url     : https://prove2.me/submissions/89e73954-c285-4926-b816-9449e7dcda5c

import Mathlib
import Definitions.hex_bd.hex_82.Def_RobustFcstAgg_ivlSet
import Definitions.hex_9e.hex_6e.Def_RobustFcstAgg_IsIvlMinimizer
import Definitions.hex_5b.hex_d6.Def_RobustFcstAgg_chebHat

set_option autoImplicit false

open Polynomial RobustFcstAgg

namespace ChebAux

/-- A polynomial of degree at most one with `p(0) = 1` is `1 + b x`. -/
theorem eval_lin (p : ℝ[X]) (hdeg : p.natDegree ≤ 1) (h0 : p.eval 0 = 1) (x : ℝ) :
    p.eval x = 1 + p.coeff 1 * x := by
  have e := congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hdeg)
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C, coeff_zero_eq_eval_zero, h0] at e
  rw [e]
  ring

/-- The values of the transformed Chebyshev polynomial of degree one. -/
theorem chebHat_eval (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    (chebHat n 1).eval x = 1 + (-2 / ((n : ℝ) + 1)) * x := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
  simp [chebHat]
  field_simp
  ring

theorem chebHat_eq (n : ℕ) (hn : 2 ≤ n) :
    chebHat n 1 = C (-2 / ((n : ℝ) + 1)) * X + C 1 := by
  apply Polynomial.funext
  intro x
  rw [chebHat_eval n hn, eval_add, eval_mul, eval_C, eval_X, eval_C]
  ring

/-- The bound for the extremal polynomial. -/
theorem bnd (N x : ℝ) (hN : 2 ≤ N) (h1 : 1 ≤ x) (h2 : x ≤ N) :
    |1 + (-2 / (N + 1)) * x| ≤ (N - 1) / (N + 1) := by
  have hs : 0 < N + 1 := by linarith
  have e : 1 + (-2 / (N + 1)) * x = (N + 1 - 2 * x) / (N + 1) := by
    field_simp
    ring
  rw [e, abs_le]
  constructor
  · rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  · exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- The lower bound, and the slope in the case of equality. -/
theorem lower (N b E : ℝ) (hN : 2 ≤ N) (h1 : 1 + b * 1 ≤ E) (h2 : -E ≤ 1 + b * N) :
    (N - 1) / (N + 1) ≤ E := by
  have hs : 0 < N + 1 := by linarith
  rw [div_le_iff₀ hs]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ N)
  nlinarith

theorem slope (N b : ℝ) (hN : 2 ≤ N) (h1 : 1 + b * 1 ≤ (N - 1) / (N + 1))
    (h2 : -((N - 1) / (N + 1)) ≤ 1 + b * N) : b = -2 / (N + 1) := by
  have hs : 0 < N + 1 := by linarith
  have e1 : (N - 1) / (N + 1) - 1 = -2 / (N + 1) := by
    field_simp
    ring
  have e2 : -((N - 1) / (N + 1)) - 1 = (-2 / (N + 1)) * N := by
    field_simp
    ring
  apply le_antisymm
  · linarith
  · have h3 : (-2 / (N + 1)) * N ≤ b * N := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)

end ChebAux

open ChebAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (ivlSet n 1) (((n : ℝ) - 1) / ((n : ℝ) + 1)) ∧
    IsIvlMinimizer n 1 (chebHat n 1) ∧
    ∀ p : ℝ[X], IsIvlMinimizer n 1 p → p = chebHat n 1 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) n := ⟨le_rfl, by linarith⟩
  have hmemN : (n : ℝ) ∈ Set.Icc (1 : ℝ) n := ⟨by linarith, le_rfl⟩
  have hdeg : (chebHat n 1).natDegree ≤ 1 := by
    rw [chebHat_eq n hn]
    exact natDegree_linear_le
  have h0 : (chebHat n 1).eval 0 = 1 := by
    rw [chebHat_eval n hn]
    ring
  have hbnd : ∀ x ∈ Set.Icc (1 : ℝ) n,
      |(chebHat n 1).eval x| ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    intro x hx
    rw [chebHat_eval n hn]
    exact bnd n x hN hx.1 hx.2
  have hleast : IsLeast (ivlSet n 1) (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
    constructor
    · exact ⟨chebHat n 1, hdeg, h0, hbnd⟩
    · rintro E ⟨p, hp, hp0, hpb⟩
      have a1 := (abs_le.1 (hpb 1 hmem1)).2
      have a2 := (abs_le.1 (hpb n hmemN)).1
      rw [eval_lin p hp hp0] at a1 a2
      exact lower n (p.coeff 1) E hN a1 a2
  refine ⟨hleast, ⟨hdeg, h0, _, hleast, hbnd⟩, ?_⟩
  rintro p ⟨hp, hp0, E, hE, hpb⟩
  have hEq : E = ((n : ℝ) - 1) / ((n : ℝ) + 1) := hE.unique hleast
  subst hEq
  have a1 := (abs_le.1 (hpb 1 hmem1)).2
  have a2 := (abs_le.1 (hpb n hmemN)).1
  rw [eval_lin p hp hp0] at a1 a2
  have hb := slope n (p.coeff 1) hN a1 a2
  apply Polynomial.funext
  intro x
  rw [eval_lin p hp hp0, chebHat_eval n hn, hb]


