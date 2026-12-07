-- Prove2me | solution 2 for FairSelling.FeigeNorkin.fnC_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:28.966666+00:00
-- url     : https://prove2.me/submissions/cffec5a8-0e23-4b2c-841d-a4e5ce7dfe14

import Mathlib
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.FeigeNorkin
theorem solution : (∑ j, fnC j) = 108 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
