-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_adaboost_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:01:02.025244+00:00
-- url     : https://prove2.me/submissions/e51748b7-bd90-4ee1-9241-12abfd3b7009

import Mathlib

open Finset in
theorem solution (m T : ℕ) (hm : 0 < m) (u : ℕ → Fin m → ℝ) (α : ℕ → ℝ)
    (D : ℕ → Fin m → ℝ) (Z : ℕ → ℝ)
    (hD1 : ∀ i, D 1 i = 1 / m)
    (hZ : ∀ t, 1 ≤ t → Z t = ∑ i, D t i * Real.exp (-(α t * u t i)))
    (hD : ∀ t, 1 ≤ t → ∀ i, D (t + 1) i = D t i * Real.exp (-(α t * u t i)) / Z t) :
    ((univ.filter (fun i : Fin m => ∑ t ∈ Icc 1 T, α t * u t i ≤ 0)).card : ℝ) / m ≤
      ∏ t ∈ Icc 1 T, Z t := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  set f : ℕ → Fin m → ℝ := fun n i => ∑ t ∈ Icc 1 n, α t * u t i with hf
  set P : ℕ → ℝ := fun n => ∏ t ∈ Icc 1 n, Z t with hP
  -- closed form of the distributions
  have key : ∀ n : ℕ, (∀ i, D (n + 1) i = Real.exp (-(f n i)) / (m * P n)) ∧ 0 < P n ∧
      ∑ i, D (n + 1) i = 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => ?_, by simp [hP], ?_⟩
      · simp [hf, hP, hD1 i]
      · simp only [zero_add, hD1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hDpos : ∀ i, 0 < D (n + 1) i := fun i => by rw [h1 i]; positivity
      have hZpos : 0 < Z (n + 1) := by
        rw [hZ (n + 1) (by omega)]
        exact sum_pos (fun i _ => mul_pos (hDpos i) (Real.exp_pos _)) hne
      have hPs : P (n + 1) = P n * Z (n + 1) := by
        simp only [hP]; rw [prod_Icc_succ_top (by omega)]
      have hfs : ∀ i, f (n + 1) i = f n i + α (n + 1) * u (n + 1) i := by
        intro i; simp only [hf]; rw [sum_Icc_succ_top (by omega)]
      refine ⟨fun i => ?_, by rw [hPs]; positivity, ?_⟩
      · rw [hD (n + 1) (by omega) i, h1 i, hPs, hfs i, neg_add, Real.exp_add]
        field_simp
      · simp_rw [hD (n + 1) (by omega)]
        rw [← sum_div, ← hZ (n + 1) (by omega)]
        exact div_self hZpos.ne'
  obtain ⟨h1, h2, h3⟩ := key T
  -- ∑ exp(-f) = m P
  have hsum : ∑ i, Real.exp (-(f T i)) = m * P T := by
    have : ∑ i, Real.exp (-(f T i)) / (m * P T) = 1 := by
      rw [← h3]; exact sum_congr rfl fun i _ => (h1 i).symm
    rw [← sum_div, div_eq_one_iff_eq (by positivity)] at this
    exact this
  -- indicator ≤ exp(-f)
  have hcard : ((univ.filter (fun i : Fin m => f T i ≤ 0)).card : ℝ) ≤
      ∑ i, Real.exp (-(f T i)) := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · have : 0 ≤ -(f T i) := by linarith
      linarith [Real.add_one_le_exp (-(f T i))]
    · exact (Real.exp_pos _).le
  rw [div_le_iff₀ hmR]
  change ((univ.filter (fun i : Fin m => f T i ≤ 0)).card : ℝ) ≤ P T * m
  linarith
