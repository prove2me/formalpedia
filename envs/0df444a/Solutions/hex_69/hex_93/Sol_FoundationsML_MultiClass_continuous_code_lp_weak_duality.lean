-- Prove2me | solution 1 for FoundationsML.MultiClass.continuous_code_lp_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:13.301407+00:00
-- url     : https://prove2.me/submissions/eba01941-5894-40e1-a73f-fe2836bd4dd0

import Mathlib

open Finset

theorem solution {m k l : ℕ} (h : Fin m → Fin l → ℝ) (y : Fin m → Fin k) (β : ℝ) (hβ : 0 ≤ β) :
    let b : Fin m → Fin k → ℝ := fun i r => 1 - (if y i = r then 1 else 0)
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let score : (Fin k → Fin l → ℝ) → Fin m → Fin k → ℝ := fun M i r => ∑ t, h i t * M r t
    let Feas : (Fin k → Fin l → ℝ) → (Fin m → ℝ) → Prop := fun M ξ =>
      ∀ i r, b i r ≤ ξ i + score M i (y i) - score M i r
    -- (a) p = 1: the auxiliary variables `α ≥ ±M` can be taken to be `|M|`, so the LP is (14)
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : Fin k → Fin l → ℝ), (∀ r t, M r t ≤ α r t ∧ -M r t ≤ α r t) →
      β * ∑ r, ∑ t, |M r t| + ∑ i, ξ i ≤ β * ∑ r, ∑ t, α r t + ∑ i, ξ i) ∧
    -- (b) p = 1: weak duality between the primal LP and its dual
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : Fin k → Fin l → ℝ), Feas M ξ → (∀ r t, M r t ≤ α r t ∧ -M r t ≤ α r t) →
      ∀ (η : Fin m → Fin k → ℝ) (γp γm : Fin k → Fin l → ℝ),
        (∀ i r, 0 ≤ η i r) → (∀ r t, 0 ≤ γp r t ∧ 0 ≤ γm r t) → (∀ i, ∑ r, η i r = 1) →
        (∀ r t, γp r t + γm r t = β) →
        (∀ r t, ∑ i, h i t * (δ i r - η i r) = -γp r t + γm r t) →
        ∑ i, ∑ r, η i r * b i r ≤ β * ∑ r, ∑ t, α r t + ∑ i, ξ i) ∧
    -- (c) p = ∞: weak duality between the primal LP and its dual
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : ℝ), Feas M ξ → (∀ r t, M r t ≤ α ∧ -M r t ≤ α) →
      ∀ (η : Fin m → Fin k → ℝ) (γp γm : Fin k → Fin l → ℝ),
        (∀ i r, 0 ≤ η i r) → (∀ r t, 0 ≤ γp r t ∧ 0 ≤ γm r t) → (∀ i, ∑ r, η i r = 1) →
        ∑ t, ∑ r, (γp r t + γm r t) = β →
        (∀ r t, ∑ i, h i t * (δ i r - η i r) = -γp r t + γm r t) →
        ∑ i, ∑ r, η i r * b i r ≤ β * α + ∑ i, ξ i) := by
  intro b δ score Feas
  -- the common Lagrangian bound
  have key : ∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ), Feas M ξ → ∀ (η : Fin m → Fin k → ℝ) (γp γm : Fin k → Fin l → ℝ),
      (∀ i r, 0 ≤ η i r) → (∀ i, ∑ r, η i r = 1) →
      (∀ r t, ∑ i, h i t * (δ i r - η i r) = -γp r t + γm r t) →
      ∑ i, ∑ r, η i r * b i r ≤ ∑ i, ξ i + ∑ r, ∑ t, M r t * (-γp r t + γm r t) := by
    intro M ξ hF η γp γm hη hη1 hdual
    have h1 : ∑ i, ∑ r, η i r * b i r ≤
        ∑ i, ∑ r, η i r * (ξ i + score M i (y i) - score M i r) :=
      sum_le_sum fun i _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hF i r) (hη i r)
    have h2 : ∑ i, ∑ r, η i r * (ξ i + score M i (y i) - score M i r) =
        ∑ i, ξ i + ∑ r, ∑ t, M r t * ∑ i, h i t * (δ i r - η i r) := by
      have e : ∀ i, ∑ r, η i r * (ξ i + score M i (y i) - score M i r) =
          ξ i + ∑ r, ∑ t, M r t * (h i t * (δ i r - η i r)) := by
        intro i
        have hy : score M i (y i) = ∑ r, δ i r * score M i r := by
          simp [δ]
        have : ∑ r, η i r * (ξ i + score M i (y i) - score M i r) =
            ξ i * ∑ r, η i r + (∑ r, η i r) * score M i (y i) - ∑ r, η i r * score M i r := by
          rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun r _ => by ring
        rw [this, hη1 i, hy]
        simp only [score, mul_sum]
        rw [add_sub_assoc, ← sum_sub_distrib]
        rw [mul_one]
        refine congrArg (ξ i + ·) (sum_congr rfl fun r _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun t _ => by ring
      simp_rw [e, sum_add_distrib]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by rw [mul_sum]
    simp_rw [hdual] at h2
    linarith
  -- pointwise bound on the M-terms
  have pt : ∀ (M : ℝ) (a gp gm : ℝ), M ≤ a → -M ≤ a → 0 ≤ gp → 0 ≤ gm →
      M * (-gp + gm) ≤ a * (gp + gm) := by
    intro M a gp gm h1 h2 h3 h4; nlinarith
  refine ⟨fun M ξ α hα => ?_, fun M ξ α hF hα η γp γm hη hγ hη1 hγβ hdual => ?_,
    fun M ξ α hF hα η γp γm hη hγ hη1 hγβ hdual => ?_⟩
  · have : ∑ r, ∑ t, |M r t| ≤ ∑ r, ∑ t, α r t :=
      sum_le_sum fun r _ => sum_le_sum fun t _ => abs_le'.2 (hα r t)
    nlinarith
  · have := key M ξ hF η γp γm hη hη1 hdual
    have h3 : ∑ r, ∑ t, M r t * (-γp r t + γm r t) ≤ ∑ r, ∑ t, α r t * (γp r t + γm r t) :=
      sum_le_sum fun r _ => sum_le_sum fun t _ =>
        pt _ _ _ _ (hα r t).1 (hα r t).2 (hγ r t).1 (hγ r t).2
    simp_rw [hγβ, ← sum_mul] at h3
    linarith [mul_comm β (∑ r, ∑ t, α r t)]
  · have := key M ξ hF η γp γm hη hη1 hdual
    have h3 : ∑ r, ∑ t, M r t * (-γp r t + γm r t) ≤ ∑ r, ∑ t, α * (γp r t + γm r t) :=
      sum_le_sum fun r _ => sum_le_sum fun t _ =>
        pt _ _ _ _ (hα r t).1 (hα r t).2 (hγ r t).1 (hγ r t).2
    simp_rw [← mul_sum] at h3
    have hγβ' : ∑ r, ∑ t, (γp r t + γm r t) = β := by rw [sum_comm]; exact hγβ
    rw [hγβ'] at h3
    linarith [mul_comm β α]
