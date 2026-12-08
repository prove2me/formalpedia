-- Prove2me | solution 3 for TunnellMap.LagrangeGaussTests.nontie_neg_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:49.497945+00:00
-- url     : https://prove2.me/submissions/00a51112-47a9-4420-9eaa-448c12ed2a25

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-3) 5 = -1 := by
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
