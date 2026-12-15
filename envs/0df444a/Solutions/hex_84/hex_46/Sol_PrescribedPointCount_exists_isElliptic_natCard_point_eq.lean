-- Prove2me | solution 1 for PrescribedPointCount.exists_isElliptic_natCard_point_eq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:01:14.394789+00:00
-- url     : https://prove2.me/submissions/92c5c45e-562a-41e5-83a2-ed157721c7fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ea.hex_50.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd
import Theorems.hex_54.hex_ea.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_dvd

open scoped Classical

theorem solution (p : ℕ) [Fact p.Prime] (N : ℕ)
    (hN : |(N : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ)) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  let t : ℤ := (p : ℤ) + 1 - (N : ℤ)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hb : 0 ≤ 2 * Real.sqrt (p : ℝ) := by positivity
  have hsq : ((N : ℝ) - ((p : ℝ) + 1)) ^ 2 < (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [sq_lt_sq]
    simpa [abs_of_nonneg hb] using hN
  have hsq' : ((N : ℝ) - ((p : ℝ) + 1)) ^ 2 < 4 * (p : ℝ) := by
    calc ((N : ℝ) - ((p : ℝ) + 1)) ^ 2 < (2 * Real.sqrt (p : ℝ)) ^ 2 := hsq
      _ = 4 * (p : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hp0]
        norm_num
  have ht2 : t ^ 2 ≤ 4 * (p : ℤ) := by
    have hreal : ((t ^ 2 : ℤ) : ℝ) < 4 * (p : ℝ) := by
      have htcast : (t : ℝ) = (p : ℝ) + 1 - (N : ℝ) := by
        dsimp [t]
        push_cast
        ring
      have heq : ((t ^ 2 : ℤ) : ℝ) = ((N : ℝ) - ((p : ℝ) + 1)) ^ 2 := by
        push_cast
        rw [htcast]
        ring
      rw [heq]
      exact hsq'
    have : t ^ 2 < 4 * (p : ℤ) := by exact_mod_cast hreal
    exact le_of_lt this
  by_cases hdvd : (p : ℤ) ∣ t
  · obtain ⟨E, hE, htrace⟩ :=
      PrescribedPointCount.exists_isElliptic_trace_eq_of_dvd p t ht2 hdvd
    refine ⟨E, hE, ?_⟩
    have hcard : ((Nat.card E.toAffine.Point : ℤ)) = (N : ℤ) := by
      dsimp [t] at htrace
      omega
    exact_mod_cast hcard
  · obtain ⟨E, hE, htrace⟩ :=
      PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd p t ht2 hdvd
    refine ⟨E, hE, ?_⟩
    have hcard : ((Nat.card E.toAffine.Point : ℤ)) = (N : ℤ) := by
      dsimp [t] at htrace
      omega
    exact_mod_cast hcard
