-- Prove2me | solution 2 for GJKKL.greedyKernel_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:47.375101+00:00
-- url     : https://prove2.me/submissions/60d38433-b756-4b39-b3c4-871b6690db28

module
public import Definitions.hex_06.hex_c1.Def_GJKKL_History_Basic
public import Definitions.hex_8f.hex_ec.Def_GJKKL_Statement
public import Definitions.hex_c0.hex_11.Def_GJKKL_Greedy_Process
set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset Pseudorandom History
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (H : Finset (Finset V)) (h : List (Finset V)) (a : Finset V) :
    (greedyKernel H).K h a = if a ∈ avail H h then ((avail H h).card : ℝ)⁻¹ else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
