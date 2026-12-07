-- Prove2me | solution 2 for FairChores.FeigeNorkinChores.fcU_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:31.219338+00:00
-- url     : https://prove2.me/submissions/a1953475-55ee-419f-ac18-01ee20c755e1

import Mathlib
import Definitions.hex_47.hex_64.Def_RequestProject_FeigeNorkinChores
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.FeigeNorkinChores
theorem solution : (∑ j, fcU j) = 1080 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
