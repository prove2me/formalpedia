-- Prove2me | solution 3 for OAI.LaughlinFock.rowEntryChecked_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:53.311692+00:00
-- url     : https://prove2.me/submissions/25de7708-1ed7-4fd5-8525-9d55efb6aab9

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 4)) = rowEntryData_4 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_4; first | rfl | ring | abel | norm_num | simp_all | grind)
