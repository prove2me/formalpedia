-- Prove2me | solution 2 for OAI.LaughlinFock.rowEntryChecked_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:37.772863+00:00
-- url     : https://prove2.me/submissions/c9902a9c-2447-4c0b-9cb4-d67abefcc9b0

import Mathlib
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 1)) = rowEntryData_1 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_1; first | rfl | ring | abel | norm_num | simp_all | grind)
