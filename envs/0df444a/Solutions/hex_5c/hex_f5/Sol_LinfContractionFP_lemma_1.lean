-- Prove2me | solution 1 for LinfContractionFP.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:38:19.386093+00:00
-- url     : https://prove2.me/submissions/9077ae06-a119-4925-a494-e084aa47196e

import Mathlib
import Definitions.hex_b1.hex_ae.Def_LinfContractionFP_IsContraction
import Definitions.hex_6a.hex_11.Def_LinfContractionFP_clipExt

open LinfContractionFP

lemma linfFP_clip_lip (a b : ℝ) :
    |clipInterval 0 1 a - clipInterval 0 1 b| ≤ |a - b| := by
  unfold clipInterval
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

lemma linfFP_clipCube_dist {ι : Type} [Fintype ι] (x xs : ι → ℝ) (hxs : xs ∈ unitCube ι) :
    ‖clipCube x - xs‖ ≤ ‖x - xs‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have hc : clipInterval 0 1 (xs i) = xs i := by
    unfold clipInterval
    rw [min_eq_right (hxs i).2, max_eq_right (hxs i).1]
  have h := linfFP_clip_lip (x i) (xs i)
  rw [hc] at h
  simp only [Pi.sub_apply, Real.norm_eq_abs, clipCube]
  exact h.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xs) i)

lemma linfFP_clipCube_mem {ι : Type} (x : ι → ℝ) : clipCube x ∈ unitCube ι := fun i => by
  simp only [clipCube, clipInterval]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem solution {ι : Type} [Fintype ι] (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : IsContraction γ f) (xs : ι → ℝ) (hxs : xs ∈ unitCube ι)
    (hfix : f xs = xs) (x : ι → ℝ) :
    γ * ‖x - xs‖ ≤ ‖x - clipExt f x‖ ∧ ‖x - clipExt f x‖ ≤ (2 - γ) * ‖x - xs‖ := by
  have hk : ‖clipExt f x - xs‖ ≤ (1 - γ) * ‖x - xs‖ := by
    have h1 := hf.2 _ (linfFP_clipCube_mem x) _ hxs
    rw [hfix] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (linfFP_clipCube_dist x xs hxs) (by linarith))
  have e : x - clipExt f x = (x - xs) - (clipExt f x - xs) := by abel
  constructor
  · have := norm_sub_norm_le (x - xs) (clipExt f x - xs)
    rw [← e] at this
    linarith
  · have := norm_sub_le (x - xs) (clipExt f x - xs)
    rw [← e] at this
    linarith
