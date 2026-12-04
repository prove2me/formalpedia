-- Prove2me | solution 1 for PNPMission.xsat_gadget_value
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:39.026398+00:00
-- url     : https://prove2.me/submissions/10f9101c-bbe2-4bb0-8c8b-c80aeecc5a9e

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat := by
  decide
