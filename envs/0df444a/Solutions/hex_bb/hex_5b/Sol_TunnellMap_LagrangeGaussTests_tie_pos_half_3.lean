-- Prove2me | solution 3 for TunnellMap.LagrangeGaussTests.tie_pos_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:21.122651+00:00
-- url     : https://prove2.me/submissions/1d4e7f5e-d9e3-4c83-b44a-b13e3df55e11

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 1 2 = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold nearestQuot; first | rfl | ring | abel | norm_num | simp_all | grind)
