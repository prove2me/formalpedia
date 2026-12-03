-- Prove2me | solution 1 for RegAggregation.Posterior.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:15.651118+00:00
-- url     : https://prove2.me/submissions/bb1a5ba3-68c3-4618-adbe-2966e469d046

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_fc.hex_d0.Def_RegAggregation_Posterior_Model

open Matrix
open scoped BigOperators
open RegAggregation.Posterior

theorem solution (K : ℕ) (hK : 2 ≤ K) (θ : Fin 3 → ℝ)
    (hSigma : (evidenceCov K θ).PosDef) (hρ : 0 ≤ θ 2) (hN : θ 1 ≤ θ 0) :
    θ ∈ PK K := by
  -- A useful summation identity for a row with diagonal γ and off-diagonal ρ.
  have hrow (k : Fin K) :
      (∑ l : Fin K, (if k = l then θ 1 else θ 2)) =
        θ 1 + ((K : ℝ) - 1) * θ 2 := by
    calc
      (∑ l : Fin K, (if k = l then θ 1 else θ 2))
          = ∑ l : Fin K, (θ 2 + if l = k then θ 1 - θ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro l _
              by_cases h : l = k
              · subst l
                simp
              · have hk : ¬ k = l := fun hkl => h hkl.symm
                simp [h, hk]
      _ = (∑ l : Fin K, θ 2) + ∑ l : Fin K, (if l = k then θ 1 - θ 2 else 0) := by
              rw [Finset.sum_add_distrib]
      _ = (K : ℝ) * θ 2 + (θ 1 - θ 2) := by
              congr 1
              · simp [Finset.sum_const, Finset.card_univ]
              · simp
      _ = θ 1 + ((K : ℝ) - 1) * θ 2 := by ring

  -- Lower bound: use the vector (I₀, I₁, …, I_K) = (-Kγ, 1, …, 1).
  let x : Option (Fin K) → ℝ := fun i =>
    match i with
    | none => -((K : ℝ) * θ 1)
    | some _ => 1

  have hx : x ≠ 0 := by
    intro hx0
    let k : Fin K := ⟨0, by omega⟩
    have h1 : x (some k) = 1 := rfl
    rw [hx0] at h1
    norm_num at h1

  have hpos : 0 < x ⬝ᵥ (evidenceCov K θ *ᵥ x) := by
    simpa only [star_trivial] using hSigma.dotProduct_mulVec_pos hx

  have hmul_none : (evidenceCov K θ *ᵥ x) none = 0 := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_option]
    simp [evidenceCov, x, Finset.sum_const, Finset.card_univ]
    all_goals ring

  have hmul_some (k : Fin K) :
      (evidenceCov K θ *ᵥ x) (some k) =
        -((K : ℝ) * θ 1 ^ 2) + θ 1 + ((K : ℝ) - 1) * θ 2 := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_option]
    simp [evidenceCov, x]
    rw [hrow k]
    ring

  have hquad :
      x ⬝ᵥ (evidenceCov K θ *ᵥ x) =
        (K : ℝ) * (((K : ℝ) - 1) * θ 2 + θ 1 - (K : ℝ) * θ 1 ^ 2) := by
    rw [dotProduct, Fintype.sum_option]
    simp [x, hmul_none, hmul_some, Finset.sum_const, Finset.card_univ]
    ring

  rw [hquad] at hpos

  have hK0 : 0 < K := by omega
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK0
  have hden_nat : 1 < K := by omega
  have hden : 0 < (K : ℝ) - 1 := by
    rw [sub_pos]
    exact_mod_cast hden_nat

  have hinner :
      0 < ((K : ℝ) - 1) * θ 2 + θ 1 - (K : ℝ) * θ 1 ^ 2 := by
    exact (mul_pos_iff_of_pos_left hKpos).mp hpos

  have hineq :
      (((K : ℝ) * θ 1 ^ 2 - θ 1) / ((K : ℝ) - 1)) ≤ θ 2 := by
    rw [div_le_iff₀ hden]
    nlinarith only [hinner]

  -- Upper strict bound ρ < γ: test on the two coordinates k₀, k₁ with (1,-1).
  let f : Fin 2 → Option (Fin K) := fun i => some ⟨i.1, by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    simp [f] at hij
    exact Fin.ext hij

  let M : Matrix (Fin 2) (Fin 2) ℝ := (evidenceCov K θ).submatrix f f
  have hM : M.PosDef := by
    exact hSigma.submatrix hf

  let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

  have hv : v ≠ 0 := by
    intro hv0
    have h1 : v 0 = 1 := by simp [v]
    rw [hv0] at h1
    norm_num at h1

  have hMmat : M = Matrix.of (fun i j : Fin 2 => if i = j then θ 1 else θ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, f, evidenceCov, Matrix.submatrix_apply]

  have hdot_expr : v ⬝ᵥ (M *ᵥ v) = 2 * (θ 1 - θ 2) := by
    simp [dotProduct, Matrix.mulVec_apply_eq_sum, v, hMmat, Fin.sum_univ_two]
    all_goals ring

  have htwotwo : 0 < 2 * (θ 1 - θ 2) := by
    have hvpos : 0 < v ⬝ᵥ (M *ᵥ v) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
    simpa only [hdot_expr] using hvpos

  have hlt : θ 2 < θ 1 := by
    nlinarith only [htwotwo]

  rw [PK]
  exact ⟨max_le hρ hineq, hlt, hN⟩
