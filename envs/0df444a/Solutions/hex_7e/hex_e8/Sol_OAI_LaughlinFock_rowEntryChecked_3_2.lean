-- Prove2me | solution 2 for OAI.LaughlinFock.rowEntryChecked_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:37.717928+00:00
-- url     : https://prove2.me/submissions/2843d512-c6a7-466e-99dd-56e4c18d1ef8

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 3)) = rowEntryData_3 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_3; first | rfl | ring | abel | norm_num | simp_all | grind)
