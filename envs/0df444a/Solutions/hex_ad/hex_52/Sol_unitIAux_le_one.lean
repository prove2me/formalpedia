-- Prove2me | solution 1 for unitIAux.le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:47.670771+00:00
-- url     : https://prove2.me/submissions/faece51f-6f60-4a90-89cf-610fac07e0c6

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution (T : I) : T ≤ ⟨1, unitInterval.one_mem⟩:= Subtype.coe_le_coe.mp T.2.2
end unitIAux
