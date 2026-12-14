-- Prove2me | solution 4 for OAI.LaughlinFock.numericRowDataChecked_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:58:19.795963+00:00
-- url     : https://prove2.me/submissions/f51ffe79-aaf5-427b-bdc7-5dd081d761a7

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_5.map (rowToNumeric ⟨5, by decide⟩) = numericRowData_5 := by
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
  | (try unfold rowEntryList_5.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
