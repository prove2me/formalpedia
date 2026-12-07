-- Prove2me | solution 2 for Comp.DiscountedCsgQ.toDiscountedCSG_toCSG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:59:10.293386+00:00
-- url     : https://prove2.me/submissions/3f400d0d-29c3-41b9-ab20-a1a7e1f222ed

import Definitions.hex_1a.hex_02.Def_Csg_Discounted
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_1e.hex_75.Def_Comp_Basic
set_option autoImplicit true
open Comp
open Csg
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
open Comp.DiscountedCsgQ
theorem solution (G : DiscountedCsgQ S A1 A2) (h : G.WellFormed) :
    (G.toDiscountedCSG h).toCSG = G.toCsgQ.toCSG h.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
