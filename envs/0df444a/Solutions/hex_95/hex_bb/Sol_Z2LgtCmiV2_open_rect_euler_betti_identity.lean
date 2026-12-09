-- Prove2me | solution 1 for Z2LgtCmiV2.open_rect_euler_betti_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:09:06.972354+00:00
-- url     : https://prove2.me/submissions/83ebeb1a-6656-46e1-abdf-40585b9025d4

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution (nx ny : Nat) :
    (nx * (ny + 1) + (nx + 1) * ny) + 1 = (nx + 1) * (ny + 1) + nx * ny := by
  have h1 : nx * (ny + 1) = nx * ny + nx := Nat.mul_succ nx ny
  have h2 : (nx + 1) * ny = nx * ny + ny := Nat.succ_mul nx ny
  have h3 : (nx + 1) * (ny + 1) = nx * (ny + 1) + (ny + 1) := Nat.succ_mul nx (ny + 1)
  omega
