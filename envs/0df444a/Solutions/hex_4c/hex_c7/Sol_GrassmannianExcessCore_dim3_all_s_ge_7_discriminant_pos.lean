-- Prove2me | solution 1 for GrassmannianExcessCore.dim3_all_s_ge_7_discriminant_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:33:40.905939+00:00
-- url     : https://prove2.me/submissions/dd8bcc8a-33f1-4ec1-84e8-64fed50c268d

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (s : Int) (hs : 7 ≤ s) :
    let u := s - 7
    let fourDisc := ((s + 1) * (s + 2) - 6) * ((s + 1) * (s + 2) - 6) - 8 * s * (s + 1) * (s + 2) + 64
    (fourDisc = u * u * u * u + 26 * (u * u * u) + 229 * (u * u) + 716 * u + 388) ∧
    (fourDisc ≥ 388) ∧
    (grassDelta 36 84 3 16 = 24) := by
  dsimp only
  have hid :
      ((s + 1) * (s + 2) - 6) * ((s + 1) * (s + 2) - 6) - 8 * s * (s + 1) * (s + 2) + 64 =
      (s - 7) * (s - 7) * (s - 7) * (s - 7) +
      26 * ((s - 7) * (s - 7) * (s - 7)) +
      229 * ((s - 7) * (s - 7)) +
      716 * (s - 7) + 388 := by grind
  have hu : 0 ≤ s - 7 := by omega
  have hu2 : 0 ≤ (s - 7) * (s - 7) := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ (s - 7) * (s - 7) * (s - 7) := Int.mul_nonneg hu2 hu
  have hu4 : 0 ≤ (s - 7) * (s - 7) * (s - 7) * (s - 7) := Int.mul_nonneg hu3 hu
  exact ⟨hid, by omega, by unfold grassDelta; decide⟩
