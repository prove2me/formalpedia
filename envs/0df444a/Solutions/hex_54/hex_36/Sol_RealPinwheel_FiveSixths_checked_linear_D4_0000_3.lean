-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D4_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:47.263852+00:00
-- url     : https://prove2.me/submissions/65584e6d-429f-4717-8e80-c363b541eed5

import Definitions.hex_08.hex_ef.Def_RealPinwheel_FiveSixths_LinearTreeD4_0000
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 69 codeFunctionD4 linearContextD4_0000 linearTreeD4_0000 = true := by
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
  | (try unfold linearCoverCheck; try unfold codeFunctionD4; try unfold linearContextD4_0000; first | rfl | ring | abel | norm_num | simp_all | grind)
