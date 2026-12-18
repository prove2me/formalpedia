-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_price_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:21.035927+00:00
-- url     : https://prove2.me/submissions/0c63c6fa-9e2b-40c2-8796-1ed2d43f7f4e

import Mathlib

theorem solution {J : Type} [Fintype J] (Gx Gy Gxy α β B : J → ℝ) (T D ρ : ℝ)
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j < 1) (hB : ∀ j, 0 < B j) (hGx : ∀ j, 0 ≤ Gx j)
    (hD : 0 ≤ D) (hρ : ∑ j, Gy j / B j < ρ)
    (hVI : ∑ j, (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j) * Gx j ≤
      T + ∑ j, (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j) * Gxy j)
    (hT : T ≤ D) (hsm : ∀ j, Gxy j ≤ α j * Gy j + β j * Gx j) :
    (∀ j, 0 ≤ (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j)) ∧
    ∑ j, (1 - β j) / (α j * B j) * Gx j ≤ ρ ∧
    (∀ j, Gx j ≤ ρ * α j / (1 - β j) * B j) ∧
    (∀ {P : Type} [Fintype P] (τx τy x y : P → ℝ),
      0 ≤ ∑ p, (τx p - τy p) * (x p - y p) →
      ∑ p, τx p * (y p - x p) ≤ ∑ p, τy p * (y p - x p)) := by
  set U := ∑ k, Gy k / B k with hU
  have hρU : 0 < ρ - U := sub_pos.mpr hρ
  set c := (D + 1) / (ρ - U) with hc
  have hcpos : 0 < c := div_pos (by linarith) hρU
  have hlam : ∀ j, (D + 1) / ((ρ - U) * α j * B j) = c / (α j * B j) := fun j => by
    rw [hc, div_div, mul_assoc]
  simp only [hlam] at hVI ⊢
  have hlam0 : ∀ j, 0 ≤ c / (α j * B j) := fun j =>
    div_nonneg hcpos.le (mul_pos (hα j) (hB j)).le
  -- smoothness inside the sum
  have h1 : ∑ j, c / (α j * B j) * Gxy j ≤
      ∑ j, c / (α j * B j) * (α j * Gy j + β j * Gx j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsm j) (hlam0 j)
  have e1 : ∑ j, c / (α j * B j) * (α j * Gy j + β j * Gx j) =
      c * U + ∑ j, c / (α j * B j) * β j * Gx j := by
    rw [hU, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hα j).ne'; have := (hB j).ne'
    field_simp
  have e2 : ∑ j, c / (α j * B j) * Gx j - ∑ j, c / (α j * B j) * β j * Gx j =
      c * ∑ j, (1 - β j) / (α j * B j) * Gx j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hα j).ne'; have := (hB j).ne'
    field_simp
  have key : c * ∑ j, (1 - β j) / (α j * B j) * Gx j ≤ D + c * U := by linarith
  have hsum : ∑ j, (1 - β j) / (α j * B j) * Gx j ≤ ρ := by
    have h2 : ∑ j, (1 - β j) / (α j * B j) * Gx j ≤ D / c + U := by
      rw [div_add' _ _ _ hcpos.ne', le_div_iff₀ hcpos]; linarith
    have h3 : D / c ≤ ρ - U := by
      rw [hc, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨hlam0, hsum, fun j => ?_, fun τx τy x y hmono => ?_⟩
  · have hnn : ∀ k, 0 ≤ (1 - β k) / (α k * B k) * Gx k := fun k =>
      mul_nonneg (div_nonneg (by linarith [hβ k]) (mul_pos (hα k) (hB k)).le) (hGx k)
    have hj : (1 - β j) / (α j * B j) * Gx j ≤ ρ :=
      (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)).trans hsum
    have h1b : 0 < 1 - β j := by linarith [hβ j]
    have hαB : 0 < α j * B j := mul_pos (hα j) (hB j)
    rw [div_mul_eq_mul_div, div_le_iff₀ hαB] at hj
    rw [show ρ * α j / (1 - β j) * B j = ρ * (α j * B j) / (1 - β j) by ring, le_div_iff₀ h1b]
    linarith
  · have e : ∑ p, τy p * (y p - x p) - ∑ p, τx p * (y p - x p) =
        ∑ p, (τx p - τy p) * (x p - y p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
