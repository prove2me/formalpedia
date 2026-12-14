-- Prove2me | solution 3 for OAI.LaughlinFock.rowEntryChecked_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:53.508803+00:00
-- url     : https://prove2.me/submissions/c459336f-08cf-4c6d-a43f-462b5407ee30

import Mathlib
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 0)) = rowEntryData_0 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_0; first | rfl | ring | abel | norm_num | simp_all | grind)
