-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsInt_mod_eight_four_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:48.472182+00:00
-- url     : https://prove2.me/submissions/4ba65d9c-8840-4469-93e1-24604b5d3693

import Definitions.hex_b1.hex_11.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinCusps
import Definitions.hex_47.hex_0e.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinDilation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm
theorem solution (C : ℤ) : C%8=4 ↔ (4:ℤ)∣C ∧ ¬(8:ℤ)∣C := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
