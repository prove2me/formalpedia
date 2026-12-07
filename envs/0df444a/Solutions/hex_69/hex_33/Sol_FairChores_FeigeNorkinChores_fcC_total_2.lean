-- Prove2me | solution 2 for FairChores.FeigeNorkinChores.fcC_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:31.100915+00:00
-- url     : https://prove2.me/submissions/666abb13-472b-4911-9051-f7c5c8829f92

import Mathlib
import Definitions.hex_47.hex_64.Def_RequestProject_FeigeNorkinChores
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.FeigeNorkinChores
theorem solution : (∑ j, fcC j) = 1080 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
