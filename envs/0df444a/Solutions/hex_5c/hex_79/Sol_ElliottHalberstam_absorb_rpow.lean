-- Prove2me | solution 1 for ElliottHalberstam.absorb_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:44.230037+00:00
-- url     : https://prove2.me/submissions/5e2cafe5-a96e-484a-9ed9-b9519c50985f

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → Real.log x ^ κ ≤ C * (x / Real.log x ^ A) := by
  obtain ⟨K, hK, hb⟩ := exists_polylog_le_rpow (B := κ + A) (δ := 1) (by positivity) one_pos
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := hb x (by linarith)
  rw [Real.rpow_one] at h1
  have h2 : Real.log x ^ (κ + A) ≤ (2 + Real.log x) ^ (κ + A) :=
    Real.rpow_le_rpow hL.le (by linarith) (by positivity)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  rw [mul_div_assoc', le_div_iff₀ hLA, ← Real.rpow_add hL]
  exact h2.trans h1
