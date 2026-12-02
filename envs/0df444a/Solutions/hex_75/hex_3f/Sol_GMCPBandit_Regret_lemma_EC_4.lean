-- Prove2me | solution 1 for GMCPBandit.Regret.lemma_EC_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:44.085413+00:00
-- url     : https://prove2.me/submissions/325e297a-65e7-44ae-b556-6caec1645d5f

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
namespace GMCPBandit.Regret

lemma l1_split' {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) :
    l1 u = l1 (restrictTo S u) + l1 (restrictTo Sᶜ u) := by
  classical
  unfold l1 restrictTo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : j ∈ S <;> simp [h]

lemma quad_le_l1' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (m : ℝ)
    (hM : ∀ i j, |M i j| ≤ m) : |u ⬝ᵥ M.mulVec u| ≤ m * l1 u ^ 2 := by
  unfold dotProduct Matrix.mulVec dotProduct l1
  calc |∑ i, u i * ∑ j, M i j * u j| ≤ ∑ i, |u i * ∑ j, M i j * u j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * ∑ j, m * |u j| := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    _ = m * (∑ i, |u i|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.mul_sum]; ring

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (S : Finset (Fin d)) (κ0 : ℝ) (hκ0 : 0 < κ0)
    (M0 Mh : Matrix (Fin d) (Fin d) ℝ)
    (hRE : ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      l1 (restrictTo S u) ^ 2 ≤ (S.card : ℝ) / κ0 * (u ⬝ᵥ M0.mulVec u))
    (hdev : ∀ i j, |Mh i j - M0 i j| ≤ κ0 / (32 * S.card)) :
    ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      l1 (restrictTo S u) ^ 2 ≤ (S.card : ℝ) / (κ0 / 2) * (u ⬝ᵥ Mh.mulVec u) := by
  classical
  intro u hu
  set a := l1 (restrictTo S u)
  set k : ℝ := (S.card : ℝ)
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hS : S = ∅ := Finset.card_eq_zero.mp h0
    have : a = 0 := by
      unfold a l1 restrictTo; subst hS; simp
    rw [this]; simp [k, h0]
  have hk : 0 < k := by simp only [k]; exact_mod_cast hpos
  have hl1 : l1 u ≤ 4 * a := by rw [l1_split' S u]; linarith
  have hl1n : 0 ≤ l1 u := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hquad := quad_le_l1' (Mh - M0) u (κ0 / (32 * k)) (fun i j => by simpa using hdev i j)
  have hsub : u ⬝ᵥ (Mh - M0).mulVec u = u ⬝ᵥ Mh.mulVec u - u ⬝ᵥ M0.mulVec u := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub] at hquad
  have hsq : l1 u ^ 2 ≤ 16 * a ^ 2 := by nlinarith
  have hm0 : 0 ≤ κ0 / (32 * k) := by positivity
  have h1 : u ⬝ᵥ M0.mulVec u - u ⬝ᵥ Mh.mulVec u ≤ κ0 / (32 * k) * (16 * a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq hm0
    linarith [le_abs_self (u ⬝ᵥ Mh.mulVec u - u ⬝ᵥ M0.mulVec u),
      neg_abs_le (u ⬝ᵥ Mh.mulVec u - u ⬝ᵥ M0.mulVec u)]
  have h2 := hRE u hu
  have e1 : κ0 / (32 * k) * (16 * a ^ 2) = κ0 / (2 * k) * a ^ 2 := by
    field_simp; ring
  rw [e1] at h1
  -- from h2: κ0/k * a² ≤ Q0
  have h3 : κ0 / k * a ^ 2 ≤ u ⬝ᵥ M0.mulVec u := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hκ0 hk))
    calc κ0 / k * a ^ 2 ≤ κ0 / k * (k / κ0 * u ⬝ᵥ M0.mulVec u) := this
      _ = u ⬝ᵥ M0.mulVec u := by field_simp
  have h4 : κ0 / (2 * k) * a ^ 2 ≤ u ⬝ᵥ Mh.mulVec u := by
    have : κ0 / k * a ^ 2 = 2 * (κ0 / (2 * k) * a ^ 2) := by field_simp
    linarith
  calc a ^ 2 = k / (κ0 / 2) * (κ0 / (2 * k) * a ^ 2) := by field_simp
    _ ≤ k / (κ0 / 2) * (u ⬝ᵥ Mh.mulVec u) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
