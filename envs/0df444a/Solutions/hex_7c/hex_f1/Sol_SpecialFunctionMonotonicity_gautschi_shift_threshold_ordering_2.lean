-- Prove2me | solution 2 for SpecialFunctionMonotonicity.gautschi_shift_threshold_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:01:08.531185+00:00
-- url     : https://prove2.me/submissions/10dcaa12-497c-40f6-8fc0-310d365f35ac

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (p d : Int) (hp : 0 < p) (hpd : p < d) :
    p < 2 * p ∧
    2 * p < d + p ∧
    (p + d) ^ 2 < 4 * p * d + d ^ 2 ∧
    4 * p * d + d ^ 2 < (2 * p + d) ^ 2 := by
  have h1 : (4 * p * d + d ^ 2) - (p + d) ^ 2 = p * (2 * d - p) := by grind
  have h2 : (2 * p + d) ^ 2 - (4 * p * d + d ^ 2) = 4 * (p * p) := by grind
  have hp1 : 0 < p * (2 * d - p) := Int.mul_pos hp (by omega)
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  exact ⟨by omega, by omega, by omega, by omega⟩
