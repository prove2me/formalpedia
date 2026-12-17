-- Prove2me | solution 1 for GlobalTheory.LevZero.mul_div_mem_integer_iff
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:36:12.963237+00:00
-- url     : https://prove2.me/submissions/52d34bc0-9d94-4b68-b691-ec3598d1f277

import Mathlib
set_option maxHeartbeats 400000

open MeasureTheory IsDedekindDomain NumberField Matrix
open ValuativeRel
open scoped TensorProduct Classical
noncomputable section

theorem solution {k : Type} [Field k] [ValuativeRel k] {c : k} (hc : valuation k c = 1) (w z : k) :
    w * (z / c) ∈ 𝒪[k] ↔ w * z ∈ 𝒪[k] := by
  simp only [Valuation.mem_integer_iff, map_mul, map_div₀, hc, div_one]

