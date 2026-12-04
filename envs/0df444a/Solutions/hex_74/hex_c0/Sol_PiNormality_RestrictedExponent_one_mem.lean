-- Prove2me | solution 1 for PiNormality.RestrictedExponent.one_mem
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:34.393565+00:00
-- url     : https://prove2.me/submissions/311db288-24ad-4d24-8306-7d3986877094

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.RestrictedExponent
theorem solution {b : ℕ} (hb : 0 < b) (x : ℝ) : 1 ∈ approximationExponents b x := by
  apply Filter.Frequently.of_forall
  intro e
  let q : ℝ := ((b ^ e : ℕ) : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  let p : ℤ := ⌊x * q⌋
  have hlo : (p : ℝ) ≤ x * q := Int.floor_le _
  have hhi : x * q < (p : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨p, ?_⟩
  change |x - (p : ℝ) / q| ≤ q ^ (-(1 : ℝ))
  have hnonneg := sub_nonneg.mpr ((div_le_iff₀ hq).2 hlo)
  rw [abs_of_nonneg hnonneg, Real.rpow_neg_one, ← one_div]
  rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ hq]
  linarith
