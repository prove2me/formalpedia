-- Prove2me | solution 2 for Psi.numE_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:12.969545+00:00
-- url     : https://prove2.me/submissions/514f5f64-4a99-42ad-b939-703620211480

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numE (true :: t) = numE t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
