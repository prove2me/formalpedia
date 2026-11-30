-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_rate_entropy_bound_and_scale_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:40.863055+00:00
-- url     : https://prove2.me/submissions/cdad5aad-684b-410a-aa61-9455f7883e38

import Mathlib

open Real

theorem solution (α D M δ : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (hD : 0 < D) (hM : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (H : ℝ → ℝ) (hHD : ∀ u > 0, H u ≤ D * u ^ (-α)) :
    ((∫ u in (0 : ℝ)..Real.sqrt 2, Real.sqrt (H (δ * u))) + Real.sqrt (Real.log (4 * M / δ)) + 1 ≤
      (Real.sqrt D * Real.sqrt 2 ^ (1 - α / 2) / (1 - α / 2) +
        Real.sqrt (|Real.log (4 * M)| + 1 / α) + 1) * δ ^ (-α / 2)) ∧
    (∀ n : ℕ, 0 < n → (n : ℝ) ^ (-(1 / (2 + α))) ≤ 1 ∧
      1 / Real.sqrt n * ((n : ℝ) ^ (-(1 / (2 + α)))) ^ (-α / 2) = (n : ℝ) ^ (-(1 / (2 + α)))) := by
  have hb : 0 < 1 - α / 2 := by linarith
  have hδa : 1 ≤ δ ^ (-α / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
  have hδa2 : 1 ≤ δ ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
  refine ⟨?_, fun n hn => ?_⟩
  · set A : ℝ := Real.sqrt 2 with hA
    have hApos : 0 < A := by positivity
    have hpt : ∀ u ∈ Set.Ioo 0 A, Real.sqrt (H (δ * u)) ≤
        Real.sqrt D * δ ^ (-α / 2) * u ^ (-α / 2) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have h1 := hHD (δ * u) (by positivity)
      calc Real.sqrt (H (δ * u)) ≤ Real.sqrt (D * (δ * u) ^ (-α)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt D * δ ^ (-α / 2) * u ^ (-α / 2) := by
          rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow ((δ * u) ^ (-α)),
            ← Real.rpow_mul (by positivity), Real.mul_rpow hδ0.le hu0.le]
          ring_nf
    have hgint : IntervalIntegrable (fun u => Real.sqrt D * δ ^ (-α / 2) * u ^ (-α / 2))
        MeasureTheory.volume 0 A :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hgval : ∫ u in (0 : ℝ)..A, Real.sqrt D * δ ^ (-α / 2) * u ^ (-α / 2) =
        Real.sqrt D * δ ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      congr 1
      rw [Real.zero_rpow (by linarith)]
      ring_nf
    have hmain : ∫ u in (0 : ℝ)..A, Real.sqrt (H (δ * u)) ≤
        Real.sqrt D * δ ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2)) := by
      by_cases hi : IntervalIntegrable (fun u => Real.sqrt (H (δ * u))) MeasureTheory.volume 0 A
      · rw [← hgval]
        exact intervalIntegral.integral_mono_on_of_le_Ioo hApos.le hi hgint hpt
      · rw [intervalIntegral.integral_undef hi]; positivity
    -- the log term
    have hlog : Real.log (4 * M / δ) ≤ (|Real.log (4 * M)| + 1 / α) * δ ^ (-α) := by
      rw [Real.log_div (by positivity) hδ0.ne']
      have h1 : -Real.log δ ≤ δ ^ (-α) / α := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hδ0 (-α))
        rw [Real.log_rpow hδ0] at this
        rw [le_div_iff₀ hα0]; nlinarith
      have h2 : Real.log (4 * M) ≤ |Real.log (4 * M)| * δ ^ (-α) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hδa2)
      have : (|Real.log (4 * M)| + 1 / α) * δ ^ (-α) =
          |Real.log (4 * M)| * δ ^ (-α) + δ ^ (-α) / α := by ring
      rw [this]; linarith
    have hsq : Real.sqrt (Real.log (4 * M / δ)) ≤
        Real.sqrt (|Real.log (4 * M)| + 1 / α) * δ ^ (-α / 2) := by
      calc Real.sqrt (Real.log (4 * M / δ))
          ≤ Real.sqrt ((|Real.log (4 * M)| + 1 / α) * δ ^ (-α)) := Real.sqrt_le_sqrt hlog
        _ = Real.sqrt (|Real.log (4 * M)| + 1 / α) * δ ^ (-α / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (δ ^ (-α)),
            ← Real.rpow_mul hδ0.le]
          ring_nf
    calc (∫ u in (0 : ℝ)..A, Real.sqrt (H (δ * u))) + Real.sqrt (Real.log (4 * M / δ)) + 1
        ≤ Real.sqrt D * δ ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2)) +
            Real.sqrt (|Real.log (4 * M)| + 1 / α) * δ ^ (-α / 2) + δ ^ (-α / 2) := by
          linarith
      _ = (Real.sqrt D * A ^ (1 - α / 2) / (1 - α / 2) +
            Real.sqrt (|Real.log (4 * M)| + 1 / α) + 1) * δ ^ (-α / 2) := by ring
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    refine ⟨Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
      have : 0 < 1 / (2 + α) := by positivity
      linarith), ?_⟩
    rw [← Real.rpow_mul hnpos.le, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hnpos.le,
      ← Real.rpow_add hnpos]
    congr 1
    field_simp
    ring
