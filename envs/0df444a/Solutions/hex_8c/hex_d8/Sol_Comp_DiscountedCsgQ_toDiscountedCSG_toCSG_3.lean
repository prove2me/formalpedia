-- Prove2me | solution 3 for Comp.DiscountedCsgQ.toDiscountedCSG_toCSG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:06.452057+00:00
-- url     : https://prove2.me/submissions/c1ecd1a5-9864-4b6e-b51b-f47a01985997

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold G.toDiscountedCSG; try unfold toCSG; try unfold G.toCsgQ.toCSG; first | rfl | ring | abel | norm_num | simp_all | grind)
