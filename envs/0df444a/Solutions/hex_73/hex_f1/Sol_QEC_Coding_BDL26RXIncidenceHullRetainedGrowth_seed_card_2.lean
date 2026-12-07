-- Prove2me | solution 2 for QEC.Coding.BDL26RXIncidenceHullRetainedGrowth.seed_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:02.150889+00:00
-- url     : https://prove2.me/submissions/97ff3991-785a-4a94-98bd-ef7ff080a900

import Definitions.hex_4a.hex_b5.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXIncidenceHullSuccessors
import Definitions.hex_cc.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXIncidenceHullRZ
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_0d.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXIncidenceHullRetainedGrowth
set_option autoImplicit false
noncomputable section
open QEC.Coding.MultiscaleDecoder QEC.Coding.BDL26IndexedDecoder
open scoped Classical
open QEC QEC.Coding QEC.Coding.BDL26RXIncidenceHullRetainedGrowth
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RXIncidenceHullGrowth BDL26RXIncidenceHullSuccessors
open BDL26QuantitativeBounds BDL26RXDifferentialMasks
theorem solution (S : OddScale) (n : Nat) : (seed S n).card = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
