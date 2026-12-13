-- Prove2me | solution 1 for ElliottHalberstam.exists_polylog_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:41.877631+00:00
-- url     : https://prove2.me/submissions/64841ad5-f087-4194-9f74-be62cd5c80b8

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ B ≤ K * x ^ δ := by
  set ε := δ / B with hε
  have hεpos : 0 < ε := div_pos hδ hB
  refine ⟨(2 + 1 / ε) ^ B, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hεpos
  have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hεpos.le
  have h3 : 2 + Real.log x ≤ (2 + 1 / ε) * x ^ ε := by
    have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
    nlinarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (2 + Real.log x) ^ B ≤ ((2 + 1 / ε) * x ^ ε) ^ B :=
        Real.rpow_le_rpow (by linarith) h3 hB.le
    _ = (2 + 1 / ε) ^ B * x ^ δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
        congr 2
        rw [hε]; field_simp
