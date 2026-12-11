-- Prove2me | solution 1 for GKSLClosureThermalRicci.davies_p3_global_min_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:04:03.467734+00:00
-- url     : https://prove2.me/submissions/0427d163-e939-47ac-afa8-924737258daa

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (a b : Int) (hb : 0 < b) (hab : b ≤ a) :
    let val_num := 20 * (3 * b) * (3 * b) - 14 * (a + b) * (3 * b) * 10 + (2 * a * a + 5 * a * b + 2 * b * b) * 100
    (val_num = 40 * (5 * (a * a) + 2 * (a * b) - b * b)) ∧
    (0 < val_num) ∧
    (6 * b < 7 * (a + b)) ∧
    (3 * b < 5 * b) := by
  have heq : 20 * (3 * b) * (3 * b) - 14 * (a + b) * (3 * b) * 10 + (2 * a * a + 5 * a * b + 2 * b * b) * 100
      = 40 * (5 * (a * a) + 2 * (a * b) - b * b) := by grind
  have ha : 0 < a := by omega
  have h1 : b * b ≤ a * a := Int.mul_le_mul hab hab (by omega) (by omega)
  have h2 : 0 < a * a := Int.mul_pos ha ha
  have h3 : 0 < a * b := Int.mul_pos ha hb
  refine ⟨heq, by omega, by omega, by omega⟩
