-- Prove2me | solution 1 for PathJoinMonoid.T11_single_paths_miss_precisely_pm_E22
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:31:04.157958+00:00
-- url     : https://prove2.me/submissions/adb8bc47-6ebf-450b-b272-c2cd5876d8b8

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    P11.length = 11 ∧
    (M13.filter (fun x => !(P11.contains x))) = [⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩] := by
  exact ⟨rfl, rfl⟩
