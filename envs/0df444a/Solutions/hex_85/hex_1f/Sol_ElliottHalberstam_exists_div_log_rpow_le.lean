-- Prove2me | solution 1 for ElliottHalberstam.exists_div_log_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:57.4769+00:00
-- url     : https://prove2.me/submissions/018b6189-7f0b-4e27-831a-4dc4e1f87e74

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {A : ℝ} (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      y / Real.log y ^ A ≤ K * x / Real.log x ^ A := by
  obtain ⟨K₀, hK₀, hb⟩ := exists_polylog_le_rpow (B := A) (δ := 1) hA one_pos
  refine ⟨2 ^ A * K₀, by positivity, fun y x hy hyx ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  set u : ℝ := x / y with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hy0]; linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogy : 1 / 2 ≤ Real.log y := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    linarith
  have hlogx : Real.log x = Real.log y + Real.log u := by
    rw [hu, Real.log_div hx0.ne' hy0.ne']; ring
  have hlogx0 : 0 ≤ Real.log x := by rw [hlogx]; linarith
  have h1 : Real.log x ≤ Real.log y * (2 * (2 + Real.log u)) := by
    rw [hlogx]; nlinarith
  have h2 : Real.log x ^ A ≤ Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A) := by
    calc Real.log x ^ A ≤ (Real.log y * (2 * (2 + Real.log u))) ^ A :=
          Real.rpow_le_rpow hlogx0 h1 hA.le
      _ = Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A) := by
          rw [Real.mul_rpow (by linarith) (by positivity),
            Real.mul_rpow (by norm_num) (by linarith)]
  have h3 := hb u hu1
  rw [Real.rpow_one] at h3
  have hlogyA : 0 < Real.log y ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hlogxA : 0 < Real.log x ^ A := by
    refine Real.rpow_pos_of_pos ?_ A
    rw [hlogx]; linarith
  rw [div_le_div_iff₀ hlogyA hlogxA]
  have hux : u * y = x := by rw [hu]; field_simp
  calc y * Real.log x ^ A ≤ y * (Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A)) :=
        mul_le_mul_of_nonneg_left h2 hy0.le
    _ ≤ y * (Real.log y ^ A * (2 ^ A * (K₀ * u))) := by gcongr
    _ = 2 ^ A * K₀ * (u * y) * Real.log y ^ A := by ring
    _ = 2 ^ A * K₀ * x * Real.log y ^ A := by rw [hux]
