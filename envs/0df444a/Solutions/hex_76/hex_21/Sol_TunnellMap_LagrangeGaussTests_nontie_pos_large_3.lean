-- Prove2me | solution 3 for TunnellMap.LagrangeGaussTests.nontie_pos_large
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:21.152999+00:00
-- url     : https://prove2.me/submissions/9beffbc4-459c-47f5-88a0-081f51b8d903

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 7 5 = 1 := by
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
