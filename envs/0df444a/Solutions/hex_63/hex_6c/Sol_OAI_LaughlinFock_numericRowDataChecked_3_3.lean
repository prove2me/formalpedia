-- Prove2me | solution 3 for OAI.LaughlinFock.numericRowDataChecked_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:58:20.352553+00:00
-- url     : https://prove2.me/submissions/126a0645-a26a-4812-b36d-f34ea0a435cf

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_3.map (rowToNumeric ⟨3, by decide⟩) = numericRowData_3 := by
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
  | (try unfold rowEntryList_3.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
