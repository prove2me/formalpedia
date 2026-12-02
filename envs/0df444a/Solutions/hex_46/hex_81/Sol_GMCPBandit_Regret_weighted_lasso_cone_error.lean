-- Prove2me | solution 1 for GMCPBandit.Regret.weighted_lasso_cone_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:51:16.493061+00:00
-- url     : https://prove2.me/submissions/837659c6-51ba-4caa-8816-8ec1ab8d3fab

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

lemma dot_le_l1' {d : ℕ} (G u : Fin d → ℝ) (m : ℝ) (hG : ∀ j, |G j| ≤ m) :
    |G ⬝ᵥ u| ≤ m * l1 u := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hG j) (abs_nonneg _)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (S : Finset (Fin d)) (L : (Fin d → ℝ) → ℝ)
    (G w βs βh : Fin d → ℝ) (lmax lmin γ c : ℝ) (hc : 0 < c)
    (hsupp : ∀ j, j ∉ S → βs j = 0)
    (hw0 : ∀ j, 0 ≤ w j) (hwS : ∀ j ∈ S, w j ≤ lmax) (hwSc : ∀ j, j ∉ S → lmin ≤ w j)
    (hγ0 : 0 ≤ γ) (hlmax : 0 ≤ lmax) (hγ : γ < lmin) (hratio : lmax + γ ≤ 3 * (lmin - γ))
    (hopt : L βh + ∑ j, w j * |βh j| ≤ L βs + ∑ j, w j * |βs j|)
    (hconv : G ⬝ᵥ (βh - βs) ≤ L βh - L βs)
    (hgrad : ∀ j, |G j| ≤ γ)
    (hcurv : l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) →
      c * l1 (restrictTo S (βh - βs)) ^ 2 ≤ L βh - L βs - G ⬝ᵥ (βh - βs)) :
    l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) ∧
      l1 (restrictTo S (βh - βs)) ≤ (lmax + γ) / c ∧
      l1 (βh - βs) ≤ 4 * (lmax + γ) / c := by
  classical
  set u := βh - βs with hu
  set a := l1 (restrictTo S u)
  set bb := l1 (restrictTo Sᶜ u)
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hb0 : 0 ≤ bb := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hsplit : l1 u = a + bb := l1_split' S u
  have haS : a = ∑ j ∈ S, |u j| := by
    unfold a l1 restrictTo
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl (fun j hj => by simp [hj])
    · intro j _ hj; simp [hj]
  have hbS : bb = ∑ j ∈ Sᶜ, |u j| := by
    unfold bb l1 restrictTo
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)]
    · refine Finset.sum_congr rfl (fun j hj => by simp [hj])
    · intro j _ hj; simp at hj; simp [hj]
  -- penalty difference
  have hpen : ∑ j, w j * |βs j| - ∑ j, w j * |βh j| ≤ lmax * a - lmin * bb := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S, haS, hbS, Finset.mul_sum,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (Finset.sum_le_sum (fun j hj => ?_)) (Finset.sum_le_sum (fun j hj => ?_))
    · have h1 : |βs j| - |βh j| ≤ |u j| := by
        have := abs_sub_abs_le_abs_sub (βs j) (βh j)
        rw [abs_sub_comm] at this; simpa [hu] using this
      have h2 : w j * (|βs j| - |βh j|) ≤ w j * |u j| := mul_le_mul_of_nonneg_left h1 (hw0 j)
      have h3 : w j * |u j| ≤ lmax * |u j| := mul_le_mul_of_nonneg_right (hwS j hj) (abs_nonneg _)
      linarith
    · have hjS : j ∉ S := by simpa using hj
      have : βs j = 0 := hsupp j hjS
      have hu' : u j = βh j := by simp [hu, this]
      rw [this, hu']
      have := mul_le_mul_of_nonneg_right (hwSc j hjS) (abs_nonneg (βh j))
      simp; linarith
  have hGu : -(γ * (a + bb)) ≤ G ⬝ᵥ u := by
    have := dot_le_l1' G u γ hgrad
    rw [hsplit] at this
    linarith [neg_abs_le (G ⬝ᵥ u)]
  have hdiff : L βh - L βs ≤ lmax * a - lmin * bb := by linarith
  have hcone : bb ≤ 3 * a := by
    have h1 : (lmin - γ) * bb ≤ (lmax + γ) * a := by nlinarith
    have h2 : (lmin - γ) * bb ≤ (lmin - γ) * (3 * a) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hcur := hcurv hcone
  have hq : c * a ^ 2 ≤ (lmax + γ) * a := by nlinarith
  have hA : a ≤ (lmax + γ) / c := by
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]
      have : 0 ≤ lmax + γ := by linarith
      positivity
    · rw [le_div_iff₀ hc]
      nlinarith
  refine ⟨hcone, hA, ?_⟩
  rw [hsplit, mul_div_assoc]
  linarith
