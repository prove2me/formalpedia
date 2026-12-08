-- Prove2me | solution 3 for FairSelling.FeigeNorkin.fnC_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.271235+00:00
-- url     : https://prove2.me/submissions/771e63df-e443-45e7-bc09-ac6b17962fb5

import Mathlib
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.FeigeNorkin
theorem solution : (∑ j, fnC j) = 108 := by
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
  | (try unfold fnC; first | rfl | ring | abel | norm_num | simp_all | grind)
