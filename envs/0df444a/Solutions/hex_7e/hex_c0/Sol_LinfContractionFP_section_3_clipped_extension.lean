-- Prove2me | solution 1 for LinfContractionFP.section_3_clipped_extension
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:11:47.322479+00:00
-- url     : https://prove2.me/submissions/dd4a4279-eae7-4428-9599-b1c520a481bd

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

lemma linfFP_clipCube_nonexp {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    ‖clipCube x - clipCube y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, clipCube]
  exact (linfFP_clip_lip (x i) (y i)).trans
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i)

lemma linfFP_clipCube_mem {ι : Type} (x : ι → ℝ) : clipCube x ∈ unitCube ι := fun i => by
  simp only [clipCube, clipInterval]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma linfFP_clipCube_of_mem {ι : Type} (x : ι → ℝ) (hx : x ∈ unitCube ι) : clipCube x = x := by
  funext i
  simp only [clipCube, clipInterval]
  rw [min_eq_right (hx i).2, max_eq_right (hx i).1]

theorem solution {ι : Type} [Fintype ι] (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : IsContraction γ f) :
    (∀ x y : ι → ℝ, ‖clipExt f x - clipExt f y‖ ≤ (1 - γ) * ‖x - y‖) ∧
      (∀ x : ι → ℝ, clipExt f x = x ↔ x ∈ unitCube ι ∧ f x = x) ∧
      (∃! x : ι → ℝ, clipExt f x = x) := by
  have hlip : ∀ x y : ι → ℝ, ‖clipExt f x - clipExt f y‖ ≤ (1 - γ) * ‖x - y‖ := fun x y =>
    (hf.2 _ (linfFP_clipCube_mem x) _ (linfFP_clipCube_mem y)).trans
      (mul_le_mul_of_nonneg_left (linfFP_clipCube_nonexp x y) (by linarith))
  have hiff : ∀ x : ι → ℝ, clipExt f x = x ↔ x ∈ unitCube ι ∧ f x = x := by
    intro x
    constructor
    · intro h
      have hx : x ∈ unitCube ι := h ▸ hf.1 (linfFP_clipCube_mem x)
      refine ⟨hx, ?_⟩
      have := h
      simp only [clipExt, linfFP_clipCube_of_mem x hx] at this
      exact this
    · rintro ⟨hx, h⟩
      simp only [clipExt, linfFP_clipCube_of_mem x hx, h]
  refine ⟨hlip, hiff, ?_⟩
  have h0 : 0 ≤ 1 - γ := by linarith
  have hc : ContractingWith (Real.toNNReal (1 - γ)) (clipExt f) := by
    refine ⟨Real.toNNReal_lt_one.2 (by linarith), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.coe_toNNReal _ h0, dist_eq_norm, dist_eq_norm]
    exact hlip x y
  refine ⟨ContractingWith.fixedPoint _ hc, ContractingWith.fixedPoint_isFixedPt hc, ?_⟩
  intro y hy
  exact hc.fixedPoint_unique hy
