-- Prove2me | solution 1 for RobustSpecClust.Est.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:34:35.899972+00:00
-- url     : https://prove2.me/submissions/aed8e91c-b173-40ba-9e88-011ca6f60621

import Mathlib
import Definitions.hex_5b.hex_a3.Def_RobustSpecClust_Est_Setting
open MeasureTheory ProbabilityTheory

open RobustSpecClust.Est

/-- Same-cluster entry. With `R = max k t`, `X⁰ = 1` and `X̂ = 1{g < k}`:
`(R - g) (X⁰ - X̂) ≤ |k - R|`. -/
private lemma same_cluster_entry (k t g : ℝ) :
    (max k t - g) * (1 - (if g < k then (1 : ℝ) else 0)) ≤ |k - max k t| := by
  have hnn : 0 ≤ max k t - k := sub_nonneg.mpr (le_max_left k t)
  have habs : |k - max k t| = max k t - k := by
    rw [abs_sub_comm]
    exact abs_of_nonneg hnn
  rw [habs]
  by_cases h : g < k
  · -- `X̂ = 1`: the entry vanishes
    rw [if_pos h, sub_self, mul_zero]
    exact hnn
  · -- `X̂ = 0` and `k ≤ g`: the entry is `R - g ≤ R - k`
    rw [if_neg h, sub_zero, mul_one]
    exact sub_le_sub_left (not_lt.mp h) _

/-- Different-cluster entry. With `R = min k t`, `X⁰ = 0` and `X̂ = 1{g < k}`:
`(R - g) (X⁰ - X̂) ≤ |k - R|`. -/
private lemma diff_cluster_entry (k t g : ℝ) :
    (min k t - g) * (0 - (if g < k then (1 : ℝ) else 0)) ≤ |k - min k t| := by
  have hnn : 0 ≤ k - min k t := sub_nonneg.mpr (min_le_left k t)
  rw [abs_of_nonneg hnn]
  by_cases h : g < k
  · -- `X̂ = 1` and `g < k`: the entry is `g - R ≤ k - R`
    rw [if_pos h, zero_sub, mul_neg, mul_one, neg_sub]
    exact sub_le_sub_right h.le _
  · -- `X̂ = 0`: the entry vanishes
    rw [if_neg h, sub_self, mul_zero]
    exact hnn

/-- The entrywise bound on the inlier block:
`(R_ij - γ) (X⁰_ij - X̂_ij) ≤ |K_ij - R_ij|` for inliers `i`, `j`. -/
private lemma inlier_entry_bound {n m r : ℕ} (K : Matrix (Pt n m) (Pt n m) ℝ)
    (φ : Fin n → Fin r) (τin : ℝ) (τout : Fin r → Fin r → ℝ) (γ : ℝ) (i j : Fin n) :
    (refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j) - γ) *
        (trueClust (m := m) φ (Sum.inl i) (Sum.inl j) -
          robustLPSol K γ (Sum.inl i) (Sum.inl j)) ≤
      |K (Sum.inl i) (Sum.inl j) - refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j)| := by
  have hR : refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j) =
      if φ i = φ j then max (K (Sum.inl i) (Sum.inl j)) τin
      else min (K (Sum.inl i) (Sum.inl j)) (τout (φ i) (φ j)) := rfl
  have hX : trueClust (m := m) φ (Sum.inl i) (Sum.inl j) =
      if φ i = φ j then (1 : ℝ) else 0 := rfl
  have hL : robustLPSol K γ (Sum.inl i) (Sum.inl j) =
      if γ < K (Sum.inl i) (Sum.inl j) then (1 : ℝ) else 0 := rfl
  rw [hR, hX, hL]
  by_cases h : φ i = φ j
  · rw [if_pos h, if_pos h]
    exact same_cluster_entry _ _ _
  · rw [if_neg h, if_neg h]
    exact diff_cluster_entry _ _ _

/-- Lemma 3: `⟨R - γ E_N, X⁰ - X̂⟩ ≤ 2 ‖K_I - R_I‖₁`.  The bound is entrywise, and the
hypotheses `hK`, `hR` (the inlier blocks have entries in `[0, 1]`) are not needed. -/
theorem solution {n m r : ℕ} (K : Matrix (Pt n m) (Pt n m) ℝ) (φ : Fin n → Fin r) (τin : ℝ)
    (τout : Fin r → Fin r → ℝ) (γ : ℝ)
    (hK : ∀ i j, 0 ≤ inlierBlock K i j ∧ inlierBlock K i j ≤ 1)
    (hR : ∀ i j, 0 ≤ inlierBlock (refMatrix K φ τin τout γ) i j ∧
      inlierBlock (refMatrix K φ τin τout γ) i j ≤ 1) :
    frobInner (refMatrix K φ τin τout γ - γ • ones (Pt n m)) (trueClust φ - robustLPSol K γ) ≤
      2 * l1 (inlierBlock K - inlierBlock (refMatrix K φ τin τout γ)) := by
  -- the entries of `R - γ E_N`
  have hsub : ∀ a b : Pt n m, (refMatrix K φ τin τout γ - γ • ones (Pt n m)) a b =
      refMatrix K φ τin τout γ a b - γ := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, ones, Matrix.of_apply, smul_eq_mul, mul_one]
  -- `R = γ` at every entry whose row or column is an outlier
  have hlr : ∀ (i : Fin n) (o : Fin m),
      refMatrix K φ τin τout γ (Sum.inl i) (Sum.inr o) = γ := fun _ _ => rfl
  have hrl : ∀ (o : Fin m) (j : Fin n),
      refMatrix K φ τin τout γ (Sum.inr o) (Sum.inl j) = γ := fun _ _ => rfl
  have hrr : ∀ (o p : Fin m),
      refMatrix K φ τin τout γ (Sum.inr o) (Sum.inr p) = γ := fun _ _ => rfl
  -- the entries of `K_I - R_I`
  have hI : ∀ i j : Fin n,
      (inlierBlock K - inlierBlock (refMatrix K φ τin τout γ)) i j =
        K (Sum.inl i) (Sum.inl j) - refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j) :=
    fun _ _ => rfl
  -- `‖K_I - R_I‖₁ ≥ 0`
  have hl1 : 0 ≤ l1 (inlierBlock K - inlierBlock (refMatrix K φ τin τout γ)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  calc frobInner (refMatrix K φ τin τout γ - γ • ones (Pt n m)) (trueClust φ - robustLPSol K γ)
      = ∑ i : Fin n, ∑ j : Fin n,
          (refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j) - γ) *
            (trueClust (m := m) φ (Sum.inl i) (Sum.inl j) -
              robustLPSol K γ (Sum.inl i) (Sum.inl j)) := by
        -- only the inlier × inlier block contributes
        unfold frobInner
        simp only [Fintype.sum_sum_type, hsub, hlr, hrl, hrr, sub_self, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.sub_apply]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |K (Sum.inl i) (Sum.inl j) - refMatrix K φ τin τout γ (Sum.inl i) (Sum.inl j)| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          inlier_entry_bound K φ τin τout γ i j
    _ = l1 (inlierBlock K - inlierBlock (refMatrix K φ τin τout γ)) := by
        unfold l1
        simp only [hI]
    _ ≤ 2 * l1 (inlierBlock K - inlierBlock (refMatrix K φ τin τout γ)) := by
        linarith
