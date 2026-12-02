-- Prove2me | solution 1 for RobustQueueRatio.SPStability.ville_alternative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:15:37.688213+00:00
-- url     : https://prove2.me/submissions/fe8d4235-1df3-4788-8c80-21377e64de96

import Mathlib

open Matrix


lemma aux_le_zero_of_forall_pos (a c : ℝ) (h : ∀ δ : ℝ, 0 < δ → a ≤ δ * c) : a ≤ 0 := by
  by_contra ha
  rw [not_le] at ha
  have hc : 0 < |c| + 1 := by positivity
  have hδ : 0 < a / (2 * (|c| + 1)) := by positivity
  have h1 := h _ hδ
  have h2 : a / (2 * (|c| + 1)) * c ≤ a / (2 * (|c| + 1)) * |c| :=
    mul_le_mul_of_nonneg_left (le_abs_self c) hδ.le
  have h3 : a / (2 * (|c| + 1)) * |c| < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  linarith

theorem solution {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (∃ y : m → ℝ, (∀ i, 0 < y i) ∧ ∀ j, (y ᵥ* M) j < 0) ∨
      (∃ v : n → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧ ∀ i, 0 ≤ (M *ᵥ v) i) := by
  classical
  set s : Set (n → ℝ) := {x | ∀ j, x j < 0} with hs_def
  set t : Set (n → ℝ) := {x | ∃ y : m → ℝ, (∀ i, 0 < y i) ∧ x = y ᵥ* M} with ht_def
  by_cases hst : (s ∩ t).Nonempty
  · obtain ⟨x, hxs, y, hy, rfl⟩ := hst
    exact Or.inl ⟨y, hy, hxs⟩
  right
  have hdisj : Disjoint s t := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hst)
  have hs_conv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab j
    have hx' := hx j
    have hy' := hy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith
    · subst ha'
      simp at hab
      subst hab
      simpa using hy'
  have hs_open : IsOpen s := by
    have : s = ⋂ j, {x : n → ℝ | x j < 0} := by ext x; simp [hs_def]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [hy₁ i, hy₂ i]
      · subst ha'; simp at hab; subst hab; simpa using hy₂ i
    · rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul]
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  set c : n → ℝ := fun j => f (fun k => if j = k then 1 else 0) with hc_def
  have hf : ∀ x, f x = ∑ j, x j * c j := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (f : (n → ℝ) →ₗ[ℝ] ℝ) x
    simpa [smul_eq_mul, hc_def] using this
  set S : ℝ := ∑ j, c j with hS
  -- f ≤ 0 on s
  have hfs0 : ∀ x ∈ s, f x ≤ 0 := by
    intro x hx
    by_contra hpos
    rw [not_le] at hpos
    have hmem : ((|u| + 1) / f x) • x ∈ s := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (by positivity) (hx j)
    have := hfs _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith [le_abs_self u]
  -- u ≥ 0
  have hu : 0 ≤ u := by
    have : -u ≤ 0 := by
      apply aux_le_zero_of_forall_pos (-u) S
      intro δ hδ
      have hmem : (fun _ => -δ : n → ℝ) ∈ s := fun j => by simp [hδ]
      have h1 := hfs _ hmem
      rw [hf] at h1
      have : ∑ j, (-δ) * c j = -(δ * S) := by rw [← Finset.mul_sum]; ring
      rw [this] at h1
      linarith
    linarith
  -- c ≥ 0
  have hc0 : ∀ j, 0 ≤ c j := by
    intro j
    have : -c j ≤ 0 := by
      apply aux_le_zero_of_forall_pos (-c j) S
      intro δ hδ
      have hmem : (fun k => -(if j = k then 1 else 0) - δ : n → ℝ) ∈ s := by
        intro k
        simp only
        split_ifs <;> linarith
      have h1 := hfs0 _ hmem
      rw [hf] at h1
      have : ∑ k, (-(if j = k then (1:ℝ) else 0) - δ) * c k = -c j - δ * S := by
        simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hS, Finset.mul_sum]
      rw [this] at h1
      linarith
    linarith
  refine ⟨c, hc0, ?_, ?_⟩
  · intro hc
    have hf0 : ∀ x, f x = 0 := by intro x; rw [hf]; simp [hc]
    have h1 := hfs (fun _ => -1) (fun j => by norm_num)
    have h2 := hft (1 ᵥ* M) ⟨1, fun _ => one_pos, rfl⟩
    rw [hf0] at h1 h2
    linarith
  · intro i
    have key : ∀ y : m → ℝ, (∀ i, 0 < y i) → 0 ≤ y ⬝ᵥ (M *ᵥ c) := by
      intro y hy
      have h1 := hft (y ᵥ* M) ⟨y, hy, rfl⟩
      rw [hf] at h1
      have : ∑ j, (y ᵥ* M) j * c j = y ⬝ᵥ (M *ᵥ c) := by
        rw [Matrix.dotProduct_mulVec]; rfl
      linarith
    have : -(M *ᵥ c) i ≤ 0 := by
      apply aux_le_zero_of_forall_pos _ (∑ k, (M *ᵥ c) k)
      intro δ hδ
      have h1 := key (fun k => (if i = k then 1 else 0) + δ) (fun k => by
        split_ifs <;> linarith)
      have : (fun k => (if i = k then (1:ℝ) else 0) + δ) ⬝ᵥ (M *ᵥ c)
          = (M *ᵥ c) i + δ * ∑ k, (M *ᵥ c) k := by
        simp only [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      linarith
    linarith

