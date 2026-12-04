-- Prove2me | solution 1 for PNPMission.sat_gadget_value
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:22.664882+00:00
-- url     : https://prove2.me/submissions/d3cc8184-d5dd-4ab9-b800-97cbe5b3d53a

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) := by
  decide
