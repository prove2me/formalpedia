-- Prove2me | solution 1 for Prove2MeLopezPousoSeguraNodes.two_node_counterexamples
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:09:14.61225+00:00
-- url     : https://prove2.me/submissions/4cf72ba7-1a98-45bf-81d9-fed281d216b7

import Mathlib
import Definitions.hex_37.hex_f8.Def_Prove2MeLopezPousoSeguraNodes

open Prove2MeLopezPousoSeguraNodes Polynomial

namespace LPSTwoNode

lemma legendre_two : legendre 2 = C (3/2 : ℝ) * X ^ 2 - C (1/2 : ℝ) := by
  apply Polynomial.funext
  intro t
  unfold legendre
  simp [derivative_pow, derivative_mul, Nat.factorial]
  ring

lemma legendre_two_deriv : (legendre 2).derivative = C (3 : ℝ) * X := by
  rw [legendre_two]
  apply Polynomial.funext
  intro t
  simp [derivative_pow, derivative_mul]
  ring

noncomputable def xs : Fin 2 → ℝ := ![-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]

lemma xs_sq (i : Fin 2) : (xs i) ^ 2 = 1 / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [xs, inv_pow, hs]

lemma weight_xs (i : Fin 2) : weight xs i = 1 := by
  unfold weight
  rw [legendre_two_deriv]
  simp only [eval_mul, eval_C, eval_X]
  rw [mul_pow, xs_sq]
  norm_num

lemma boundary_one : boundary xs 1 = 0 := by
  unfold boundary
  rw [Fin.sum_univ_two]
  simp [weight_xs]

lemma boundary_two : boundary xs 2 = 1 := by
  unfold boundary
  rw [Fin.sum_univ_two]
  simp [weight_xs]

lemma secondary_one : secondary xs 1 = 1 / 2 := by
  unfold secondary
  have h1 : ((1 : Fin 2).val) = 1 := rfl
  rw [h1, boundary_one, boundary_two]
  norm_num

lemma partialMoment_one : partialMoment xs 1 = 2 * (Real.sqrt 3)⁻¹ := by
  unfold partialMoment
  rw [Fin.sum_univ_two]
  simp only [weight_xs]
  simp [xs]

lemma nodes_xs : Nodes xs := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro a b hab
    have : 0 < (Real.sqrt 3)⁻¹ := by positivity
    fin_cases a <;> fin_cases b <;> simp_all [xs]
  · intro i
    refine ⟨?_, ?_⟩
    · rw [IsRoot, legendre_two]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      rw [xs_sq]
      norm_num
    · have h1 : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
      have h2 : 0 < (Real.sqrt 3)⁻¹ := by positivity
      fin_cases i <;> simp [xs] <;> constructor <;> linarith

end LPSTwoNode

open Prove2MeLopezPousoSeguraNodes in
theorem solution :
    ∃ x : Fin 2 → ℝ, Nodes x ∧ secondary x 1 ≠ 0 ∧
      1-(boundary x 1)^2 ≠ 0 ∧
      Real.pi^2/75 < x 1/secondary x 1-1 ∧
      x 1/secondary x 1 = partialMoment x 1/(1-(boundary x 1)^2) := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx1 : LPSTwoNode.xs 1 = (Real.sqrt 3)⁻¹ := rfl
  refine ⟨LPSTwoNode.xs, LPSTwoNode.nodes_xs, ?_, ?_, ?_, ?_⟩
  · rw [LPSTwoNode.secondary_one]; norm_num
  · rw [LPSTwoNode.boundary_one]; norm_num
  · rw [LPSTwoNode.secondary_one, hx1]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hsl : Real.sqrt 3 < 1.7663 := by nlinarith
    have key : (Real.sqrt 3)⁻¹ / (1 / 2) - 1 = 2 / Real.sqrt 3 - 1 := by ring
    rw [key]
    have h2 : 2 / 1.7663 < 2 / Real.sqrt 3 := by
      apply div_lt_div_of_pos_left (by norm_num) hs0 hsl
    nlinarith
  · rw [LPSTwoNode.secondary_one, LPSTwoNode.boundary_one, LPSTwoNode.partialMoment_one, hx1]
    ring
