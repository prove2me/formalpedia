-- Prove2me | solution 3 for FairChores.FeigeNorkinChores.fcC_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:19.643241+00:00
-- url     : https://prove2.me/submissions/f6fb601b-9ede-4caf-8985-c2b492bcd779

import Mathlib
import Definitions.hex_47.hex_64.Def_RequestProject_FeigeNorkinChores
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.FeigeNorkinChores
theorem solution : (∑ j, fcC j) = 1080 := by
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
  | (try unfold fcC; first | rfl | ring | abel | norm_num | simp_all | grind)
