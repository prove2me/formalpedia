-- Prove2me | solution 1 for TrifferentV2.binary_box_occupancy_at_most_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:30:45.79168+00:00
-- url     : https://prove2.me/submissions/e7b59b00-d650-4f81-a901-9bb4bd28249b

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_8c.hex_28.Thm_TrifferentV2_extract_three_distinct
import Theorems.hex_79.hex_53.Thm_TrifferentV2_inBox_prevents_trifferent

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (C : List Word)
    (hC : IsTrifferentCode n C) (b : Word) :
    boxOcc C b ≤ 2 := by
  apply Classical.byContradiction
  intro hgt
  have hge3 : (C.filter (fun x => inBox x b)).length ≥ 3 := by
    rw [← List.countP_eq_length_filter]
    unfold boxOcc at hgt
    omega
  have hnd : (C.filter (fun x => inBox x b)).Nodup :=
    List.Pairwise.filter (fun x => inBox x b) hC.1
  rcases extract_three_distinct _ hnd hge3 with ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩
  rw [List.mem_filter] at hx hy hz
  have htriff := hC.2.2 x hx.1 y hy.1 z hz.1 hxy hyz hxz
  have hfalse := inBox_prevents_trifferent x y z b hx.2 hy.2 hz.2
  rw [hfalse] at htriff
  contradiction
