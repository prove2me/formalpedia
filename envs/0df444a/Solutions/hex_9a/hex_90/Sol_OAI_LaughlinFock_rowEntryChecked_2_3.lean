-- Prove2me | solution 3 for OAI.LaughlinFock.rowEntryChecked_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:53.424532+00:00
-- url     : https://prove2.me/submissions/af4e7658-2813-4112-8265-0a9fd2a78321

import Mathlib
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 2)) = rowEntryData_2 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_2; first | rfl | ring | abel | norm_num | simp_all | grind)
