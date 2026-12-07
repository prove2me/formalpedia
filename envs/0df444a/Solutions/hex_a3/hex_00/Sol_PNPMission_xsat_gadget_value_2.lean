-- Prove2me | solution 2 for PNPMission.xsat_gadget_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:12.471979+00:00
-- url     : https://prove2.me/submissions/45f0154f-8c88-4bf8-b9c8-f05944a06724

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat
theorem solution : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
