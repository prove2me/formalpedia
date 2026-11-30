-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_3_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:29:45.375817+00:00
-- url     : https://prove2.me/submissions/667d5ca8-d223-4f32-9876-3e796312f3fa

import Mathlib

theorem solution (n a₀ K I Q₂ D Q₃ : ℝ) (hn : 1 ≤ n) (ha₀ : 0 ≤ a₀)
    (hI : 0 ≤ I ∧ I ≤ K * n ^ a₀) (hQ₂ : Q₂ = n * I)
    (hD : 0 ≤ D ∧ D ≤ n ^ (2 * a₀)) (hQ₃ : Q₃ ≤ n + D * Q₂) :
    Q₂ ≤ K * n ^ (1 + a₀) ∧ Q₃ ≤ (1 + K) * n ^ (1 + 3 * a₀) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : ∀ t : ℝ, 0 < n ^ t := fun t => Real.rpow_pos_of_pos hn0 t
  have hn1 : n ^ (1 + a₀) = n * n ^ a₀ := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  have h2 : Q₂ ≤ K * n ^ (1 + a₀) := by
    rw [hQ₂, hn1]
    calc n * I ≤ n * (K * n ^ a₀) := mul_le_mul_of_nonneg_left hI.2 hn0.le
      _ = K * (n * n ^ a₀) := by ring
  refine ⟨h2, ?_⟩
  have hQ₂0 : 0 ≤ Q₂ := by rw [hQ₂]; exact mul_nonneg hn0.le hI.1
  have hexp : n ^ (2 * a₀) * n ^ (1 + a₀) = n ^ (1 + 3 * a₀) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hnle : n ≤ n ^ (1 + 3 * a₀) := by
    calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (1 + 3 * a₀) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hDQ : D * Q₂ ≤ K * n ^ (1 + 3 * a₀) := by
    calc D * Q₂ ≤ n ^ (2 * a₀) * (K * n ^ (1 + a₀)) := mul_le_mul hD.2 h2 hQ₂0 (hpos _).le
      _ = K * (n ^ (2 * a₀) * n ^ (1 + a₀)) := by ring
      _ = K * n ^ (1 + 3 * a₀) := by rw [hexp]
  linarith
