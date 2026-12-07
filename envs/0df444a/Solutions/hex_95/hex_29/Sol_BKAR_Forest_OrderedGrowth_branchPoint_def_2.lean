-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.branchPoint_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:45.118506+00:00
-- url     : https://prove2.me/submissions/d4dca60f-8cd6-40ce-86f0-7ab694f747bc

import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : OrderedGrowth F order G)
    (u : F.EdgeParam → ℝ) (ts : List ℝ) :
    h.branchPoint u ts = G.standardInterp (h.params u ts) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
