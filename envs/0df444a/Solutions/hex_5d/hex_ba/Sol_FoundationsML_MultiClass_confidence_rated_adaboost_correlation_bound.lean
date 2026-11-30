-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_adaboost_correlation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:13.488198+00:00
-- url     : https://prove2.me/submissions/44878f34-734e-461f-8107-61625bae6ac5

import Mathlib
import Theorems.hex_5e.hex_02.Thm_FoundationsML_MultiClass_confidence_rated_adaboost_training_error_bound
import Theorems.hex_35.hex_1c.Thm_FoundationsML_MultiClass_confidence_rated_alpha_choice_bound

open FoundationsML.MultiClass

open Finset in
theorem solution (m T : ℕ) (hm : 0 < m) (u : ℕ → Fin m → ℝ) (α : ℕ → ℝ)
    (D : ℕ → Fin m → ℝ) (Z r : ℕ → ℝ)
    (hD1 : ∀ i, D 1 i = 1 / m)
    (hZ : ∀ t, 1 ≤ t → Z t = ∑ i, D t i * Real.exp (-(α t * u t i)))
    (hD : ∀ t, 1 ≤ t → ∀ i, D (t + 1) i = D t i * Real.exp (-(α t * u t i)) / Z t)
    (hu : ∀ t, 1 ≤ t → ∀ i, u t i ∈ Set.Icc (-1 : ℝ) 1)
    (hr : ∀ t, 1 ≤ t → r t = ∑ i, D t i * u t i) (hr1 : ∀ t, 1 ≤ t → |r t| < 1)
    (hα : ∀ t, 1 ≤ t → α t = 1 / 2 * Real.log ((1 + r t) / (1 - r t))) :
    ((univ.filter (fun i : Fin m => ∑ t ∈ Icc 1 T, α t * u t i ≤ 0)).card : ℝ) / m ≤
      ∏ t ∈ Icc 1 T, Real.sqrt (1 - r t ^ 2) := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  -- D t is a probability distribution for t ≥ 1
  have hdist : ∀ t, 1 ≤ t → (∀ i, 0 < D t i) ∧ ∑ i, D t i = 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨fun i => by rw [hD1]; positivity, ?_⟩
      simp only [hD1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0:ℝ) < m := by exact_mod_cast hm
      field_simp
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := ih
      have hZpos : 0 < Z n := by
        rw [hZ n hn]; exact sum_pos (fun i _ => mul_pos (h1 i) (Real.exp_pos _)) hne
      refine ⟨fun i => by rw [hD n hn i]; have := h1 i; positivity, ?_⟩
      simp_rw [hD n hn]
      rw [← sum_div, ← hZ n hn]
      exact div_self hZpos.ne'
  have h1 := confidence_rated_adaboost_training_error_bound m T hm u α D Z hD1 hZ hD
  refine le_trans h1 (prod_le_prod (fun t ht => ?_) (fun t ht => ?_))
  · have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
    rw [hZ t ht1]
    exact sum_nonneg fun i _ => mul_nonneg ((hdist t ht1).1 i).le (Real.exp_pos _).le
  · have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
    obtain ⟨hp, hs⟩ := hdist t ht1
    have hb := (confidence_rated_alpha_choice_bound m (D t) (u t) (fun i => (hp i).le) hs
      (hu t ht1)).2 (by rw [← hr t ht1]; exact hr1 t ht1)
    rw [← hr t ht1] at hb
    rw [hZ t ht1]
    simp_rw [hα t ht1]
    exact hb
