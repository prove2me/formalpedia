-- Prove2me | solution 1 for SubstitutePricing.Dynamic.step_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:34:06.640744+00:00
-- url     : https://prove2.me/submissions/a6058f55-f1cb-4cc7-b447-753ac26582c4

import Definitions.hex_5a.hex_c4.Def_SubstitutePricing_Dynamic_Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open SubstitutePricing.Dynamic

theorem solution (M : Model) (hM : M.Assumptions)
    (x : Fin M.n → ℕ) (hS : (M.S x).Nonempty) :
    (∀ r : Fin M.n → ℝ,
      (∀ i ∈ M.S x, 0 < M.P x r i ∧ M.P x r i < 1) ∧
      0 < M.P0 x r ∧ M.P0 x r < 1 ∧
      (∑ i ∈ M.S x, M.P x r i) + M.P0 x r = 1 ∧
      (∀ i ∈ M.S x,
        r i = M.a i - M.u0 - M.μ * Real.log (M.P x r i) +
          M.μ * Real.log (M.P0 x r))) ∧
    (∀ (p : Fin M.n → ℝ) (p0 : ℝ),
      (∀ i ∈ M.S x, 0 < p i) → 0 < p0 →
      (∑ i ∈ M.S x, p i) + p0 = 1 →
      let r : Fin M.n → ℝ :=
        fun i => M.a i - M.u0 - M.μ * Real.log (p i) + M.μ * Real.log p0
      (∀ i ∈ M.S x, M.P x r i = p i) ∧ M.P0 x r = p0) := by
  have hmu : M.μ ≠ 0 := ne_of_gt hM.mu_pos
  constructor
  · intro r
    have hsumpos : 0 < ∑ j ∈ M.S x, Real.exp ((M.a j - r j) / M.μ) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) hS
    have hden : 0 < M.den x r := by
      exact add_pos hsumpos (Real.exp_pos _)
    have hsumP : (∑ i ∈ M.S x, M.P x r i) =
        (∑ i ∈ M.S x, Real.exp ((M.a i - r i) / M.μ)) / M.den x r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Model.P, if_pos hi]
    refine ⟨?_, div_pos (Real.exp_pos _) hden, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Model.P, if_pos hi]
      constructor
      · exact div_pos (Real.exp_pos _) hden
      · apply (div_lt_one hden).2
        have hle := Finset.single_le_sum (fun j (_ : j ∈ M.S x) => (Real.exp_pos ((M.a j - r j) / M.μ)).le) hi
        dsimp [Model.den]
        linarith [Real.exp_pos (M.u0 / M.μ)]
    · apply (div_lt_one hden).2
      dsimp [Model.den]
      linarith
    · rw [hsumP]
      change _ + Real.exp (M.u0 / M.μ) / M.den x r = 1
      rw [← add_div]
      exact div_self (ne_of_gt hden)
    · intro i hi
      simp only [Model.P, if_pos hi, Model.P0]
      rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt hden),
        Real.log_div (Real.exp_ne_zero _) (ne_of_gt hden),
        Real.log_exp, Real.log_exp]
      field_simp [hmu]
      <;> ring
  · intro p p0 hp hp0 hnorm
    dsimp only
    let r : Fin M.n → ℝ :=
      fun i => M.a i - M.u0 - M.μ * Real.log (p i) + M.μ * Real.log p0
    have hexp : ∀ i ∈ M.S x, Real.exp ((M.a i - r i) / M.μ) =
        p i * Real.exp (M.u0 / M.μ) / p0 := by
      intro i hi
      have hexponent : (M.a i - r i) / M.μ =
          Real.log (p i) + M.u0 / M.μ - Real.log p0 := by
        dsimp [r]
        field_simp [hmu]
        <;> ring
      rw [hexponent, Real.exp_sub, Real.exp_add,
        Real.exp_log (hp i hi), Real.exp_log hp0]
    have hsum : (∑ i ∈ M.S x, Real.exp ((M.a i - r i) / M.μ)) =
        (∑ i ∈ M.S x, p i) * Real.exp (M.u0 / M.μ) / p0 := by
      simp only [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl hexp
    have hdeneq : M.den x r = Real.exp (M.u0 / M.μ) / p0 := by
      unfold Model.den
      rw [hsum]
      apply (eq_div_iff (ne_of_gt hp0)).2
      field_simp [ne_of_gt hp0]
      nlinarith [hnorm]
    change (∀ i ∈ M.S x, M.P x r i = p i) ∧ M.P0 x r = p0
    constructor
    · intro i hi
      simp only [Model.P, if_pos hi]
      rw [hexp i hi, hdeneq]
      field_simp [ne_of_gt hp0, Real.exp_ne_zero]
    · unfold Model.P0
      rw [hdeneq]
      field_simp [ne_of_gt hp0, Real.exp_ne_zero]
