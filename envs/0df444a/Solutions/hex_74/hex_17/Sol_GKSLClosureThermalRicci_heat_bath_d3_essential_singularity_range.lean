-- Prove2me | solution 1 for GKSLClosureThermalRicci.heat_bath_d3_essential_singularity_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:05:28.226319+00:00
-- url     : https://prove2.me/submissions/234e84d9-86bc-4f36-8697-e4023f8d7563

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0
import Theorems.hex_a6.hex_64.Thm_GKSLClosureThermalRicci_sq_nonneg

open GKSLClosureThermalRicci

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (10 * (a * a - a * b + b * b) - 2 * (a * a + 3 * (a * b) + b * b) = 8 * ((a - b) * (a - b))) ∧
    (2 * (a * a + 3 * (a * b) + b * b) ≤ 10 * (a * a - a * b + b * b)) ∧
    ((a * a + 3 * (a * b) + b * b) - (a * a - a * b + b * b) = 4 * (a * b)) ∧
    (a * a - a * b + b * b < a * a + 3 * (a * b) + b * b) := by
  have hsq := sq_nonneg (a - b)
  have hab : 0 < a * b := Int.mul_pos ha hb
  have h1 : 10 * (a * a - a * b + b * b) - 2 * (a * a + 3 * (a * b) + b * b) = 8 * ((a - b) * (a - b)) := by grind
  have h2 : (a * a + 3 * (a * b) + b * b) - (a * a - a * b + b * b) = 4 * (a * b) := by grind
  exact ⟨h1, by omega, h2, by omega⟩
