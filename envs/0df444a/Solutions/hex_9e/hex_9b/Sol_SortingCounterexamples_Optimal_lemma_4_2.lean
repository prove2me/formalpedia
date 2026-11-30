-- Prove2me | solution 1 for SortingCounterexamples.Optimal.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:26.442546+00:00
-- url     : https://prove2.me/submissions/33d2cdff-fd73-4cd5-9eba-2c745533b772

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Definitions.hex_7d.hex_9c.Def_SortingCounterexamples_Optimal_WeightedUpdate

open SortingCounterexamples.Optimal

theorem F3_gap_affine {n : ℕ} (π : Ranking n) (s : ItemPair n) (x y : Fin n → ℝ) (a b : ℝ) :
    gap π s (a • x + b • y) = a * gap π s x + b * gap π s y := by
  simp only [gap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem F3_loss_convex {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (π : Ranking n) (s : ItemPair n)
    (x y : Fin n → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    loss γ π s (a • x + b • y) ≤ a * loss γ π s x + b * loss γ π s y := by
  unfold loss
  rw [F3_gap_affine]
  have h1 := le_max_left (1 + γ * n * gap π s x) 0
  have h2 := le_max_left (1 + γ * n * gap π s y) 0
  have h3 := le_max_right (1 + γ * n * gap π s x) 0
  have h4 := le_max_right (1 + γ * n * gap π s y) 0
  apply max_le
  · have e : 1 + γ * n * (a * gap π s x + b * gap π s y)
        = a * (1 + γ * n * gap π s x) + b * (1 + γ * n * gap π s y) := by
      rw [← one_mul (1:ℝ)]; nth_rewrite 1 [← hab]; ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · positivity

theorem F3_step_lc {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (π : Ranking n) (s : ItemPair n)
    (w : (Fin n → ℝ) → ℝ) (hw : ConvexOptimization.LogConcaveOn (cube n) w) :
    ConvexOptimization.LogConcaveOn (cube n) (fun x => w x * Real.exp (-loss γ π s x)) := by
  refine ⟨fun x hx => mul_nonneg (hw.1 x hx) (Real.exp_pos _).le, ?_⟩
  intro x hx y hy a b ha hb hab
  have hwx := hw.1 x hx
  have hwy := hw.1 y hy
  rw [Real.mul_rpow hwx (Real.exp_pos _).le, Real.mul_rpow hwy (Real.exp_pos _).le]
  have hE : Real.exp (-loss γ π s x) ^ a * Real.exp (-loss γ π s y) ^ b
      ≤ Real.exp (-loss γ π s (a • x + b • y)) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := F3_loss_convex γ hγ π s x y a b ha hb hab
    linarith
  have hW := hw.2 x hx y hy a b ha hb hab
  calc w x ^ a * Real.exp (-loss γ π s x) ^ a * (w y ^ b * Real.exp (-loss γ π s y) ^ b)
      = (w x ^ a * w y ^ b) * (Real.exp (-loss γ π s x) ^ a * Real.exp (-loss γ π s y) ^ b) := by ring
    _ ≤ w (a • x + b • y) * Real.exp (-loss γ π s (a • x + b • y)) := by
      apply mul_le_mul hW hE (by positivity)
      exact le_trans (by positivity) hW

theorem F3_foldl_lc {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (h : Transcript n) :
    ∀ w : (Fin n → ℝ) → ℝ, ConvexOptimization.LogConcaveOn (cube n) w →
      ConvexOptimization.LogConcaveOn (cube n)
        (h.foldl (fun w e => fun x => w x * Real.exp (-loss γ e.1 e.2 x)) w) := by
  induction h with
  | nil => intro w hw; simpa using hw
  | cons e t ih =>
    intro w hw
    simp only [List.foldl_cons]
    exact ih _ (F3_step_lc γ hγ e.1 e.2 w hw)

theorem solution {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (h : Transcript n) :
    ConvexOptimization.LogConcaveOn (cube n) (weightAfter γ h) := by
  apply F3_foldl_lc γ hγ h
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  intro x _ y _ a b ha hb hab
  simp
