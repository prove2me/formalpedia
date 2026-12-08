-- Prove2me | solution 3 for GJKKL.greedyKernel_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:46.657952+00:00
-- url     : https://prove2.me/submissions/63e4c8bb-9ba8-445c-acb6-d7cfc9131e65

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
