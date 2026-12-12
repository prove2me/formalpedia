-- Prove2me | solution 2 for SpecialFunctionMonotonicity.digamma_upper_kernel_series_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:52:20.572776+00:00
-- url     : https://prove2.me/submissions/5a0fe04b-9016-48e9-a832-adde2f08dada

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) ∧
    (2 ≤ m → 0 < 8 * (m - 1) * (2 * m + 3)) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hid : 4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) := by
    have h1 : 4 * (2 * ((m - 1) + 1)) * (2 * ((m - 1) + 1) + 1)
              = 24 + 8 * (m - 1) * (2 * ((m - 1) + 1) + 3) := by grind
    rw [← hm_eq] at h1
    exact h1
  refine ⟨hid, fun h2 => ?_⟩
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
