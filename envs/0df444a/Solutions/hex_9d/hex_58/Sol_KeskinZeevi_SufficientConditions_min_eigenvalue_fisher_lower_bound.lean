-- Prove2me | solution 1 for KeskinZeevi.SufficientConditions.min_eigenvalue_fisher_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:35:23.258635+00:00
-- url     : https://prove2.me/submissions/f323c9a7-7a62-4f55-a2f2-fbba242ac073

import Mathlib
import Definitions.hex_3a.hex_5c.Def_KeskinZeevi_SufficientConditions_LeastSquares

open KeskinZeevi.SufficientConditions Matrix

theorem solution (l u : ℝ) (hl : 0 ≤ l) (hlu : l < u)
    (p : ℕ → ℝ) (t : ℕ) (hp : ∀ s ∈ Finset.Icc 1 t, p s ∈ Set.Icc l u) :
    (1 / (1 + u ^ 2 + (u - l) ^ 2)) * infoMetricOf p t ≤ minRayleigh (fisherOf p t) := by
  set S1 := ∑ s ∈ Finset.Icc 1 t, p s with hS1
  set S2 := ∑ s ∈ Finset.Icc 1 t, p s ^ 2 with hS2
  have hcard : ((Finset.Icc 1 t).card : ℝ) = t := by simp
  have hJ : (t : ℝ) * infoMetricOf p t = t * S2 - S1 ^ 2 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [S1]
    have ht' : (t : ℝ) ≠ 0 := by positivity
    unfold infoMetricOf avgPriceOf
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← hS1, ← hS2]
    field_simp
    ring
  have hJnn : 0 ≤ infoMetricOf p t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS2le : S2 ≤ t * u ^ 2 := by
    have : S2 ≤ ∑ s ∈ Finset.Icc 1 t, u ^ 2 := Finset.sum_le_sum (fun s hs => by
      obtain ⟨h1, h2⟩ := hp s hs
      exact pow_le_pow_left₀ (hl.trans h1) h2 2)
    simpa [hcard] using this
  have hK : 0 < 1 + u ^ 2 + (u - l) ^ 2 := by positivity
  have hne : Nonempty {y : Fin 2 → ℝ // y 0 ^ 2 + y 1 ^ 2 = 1} := ⟨⟨![1, 0], by simp⟩⟩
  unfold minRayleigh
  refine le_ciInf (fun y => ?_)
  obtain ⟨y, hy⟩ := y
  have hq : y ⬝ᵥ (fisherOf p t *ᵥ y) = ∑ s ∈ Finset.Icc 1 t, (y 0 + y 1 * p s) ^ 2 := by
    unfold fisherOf
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    ring
  have hq' : ∑ s ∈ Finset.Icc 1 t, (y 0 + y 1 * p s) ^ 2
      = t * y 0 ^ 2 + 2 * S1 * y 0 * y 1 + S2 * y 1 ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.mul_sum, mul_pow]
    rw [← hS2, ← hS1]
    ring
  have hqnn : 0 ≤ ∑ s ∈ Finset.Icc 1 t, (y 0 + y 1 * p s) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hq]
  rw [hq'] at hqnn ⊢
  -- SOS: (t + S2) q - (t S2 - S1²)(a² + b²) = (t a + S1 b)² + (S1 a + S2 b)²
  have hsos : (t * S2 - S1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) ≤
      (t + S2) * (t * y 0 ^ 2 + 2 * S1 * y 0 * y 1 + S2 * y 1 ^ 2) := by
    nlinarith [sq_nonneg (t * y 0 + S1 * y 1), sq_nonneg (S1 * y 0 + S2 * y 1)]
  rw [hy, mul_one, ← hJ] at hsos
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0
    have : infoMetricOf p 0 = 0 := by simp [infoMetricOf]
    rw [this, mul_zero]; exact hqnn
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
  set q := t * y 0 ^ 2 + 2 * S1 * y 0 * y 1 + S2 * y 1 ^ 2
  have h1 : (t : ℝ) * infoMetricOf p t ≤ t * (q * (1 + u ^ 2 + (u - l) ^ 2)) := by
    nlinarith [mul_nonneg (mul_nonneg htpos.le (sq_nonneg (u - l))) hqnn, mul_le_mul_of_nonneg_left hS2le hqnn]
  exact le_of_mul_le_mul_left h1 htpos
