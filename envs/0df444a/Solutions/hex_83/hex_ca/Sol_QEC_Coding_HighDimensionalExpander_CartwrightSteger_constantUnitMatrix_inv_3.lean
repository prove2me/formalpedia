-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrix_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:56:53.357833+00:00
-- url     : https://prove2.me/submissions/1cc3b5c3-e5f8-4b30-8a29-6e85efa09957

import Definitions.hex_f7.hex_8f.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingStabilizer
import Definitions.hex_f1.hex_88.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_InfinityAction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem solution
    (P : BasePrime) (r : Rank) (u : (ConstantExtension P r)ˣ) :
    (constantUnitMatrix P r u)⁻¹ = constantUnitMatrix P r u⁻¹ := by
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
  | (try unfold constantUnitMatrix; first | rfl | ring | abel | norm_num | simp_all | grind)
