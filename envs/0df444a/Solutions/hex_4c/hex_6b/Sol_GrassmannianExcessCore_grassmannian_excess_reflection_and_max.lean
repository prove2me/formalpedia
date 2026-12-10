-- Prove2me | solution 1 for GrassmannianExcessCore.grassmannian_excess_reflection_and_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:32:34.361788+00:00
-- url     : https://prove2.me/submissions/c595d618-de5b-4f29-83e4-347d07a450ab

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (N B d r : Int) :
    (grassDelta N B d (N - d - r) = grassDelta N B d r) ∧
    (4 * grassDelta N B d r =
      (N - d) * (N - d) - (2 * r - (N - d)) * (2 * r - (N - d)) - 4 * (d * B - d - 1)) ∧
    (4 * grassDelta N B d r ≤ (N - d) * (N - d) - 4 * (d * B - d - 1)) := by
  have hsym : grassDelta N B d (N - d - r) = grassDelta N B d r := by
    unfold grassDelta; grind
  have hsq : 4 * grassDelta N B d r =
      (N - d) * (N - d) - (2 * r - (N - d)) * (2 * r - (N - d)) - 4 * (d * B - d - 1) := by
    unfold grassDelta; grind
  have hnn : 0 ≤ (2 * r - (N - d)) * (2 * r - (N - d)) := by
    by_cases h0 : 0 ≤ 2 * r - (N - d)
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact ⟨hsym, hsq, by omega⟩
