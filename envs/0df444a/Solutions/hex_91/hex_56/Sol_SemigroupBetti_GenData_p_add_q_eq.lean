-- Prove2me | solution 1 for SemigroupBetti.GenData.p_add_q_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T03:04:16.148337+00:00
-- url     : https://prove2.me/submissions/529d3567-284c-4d3c-938d-9ab3a94ab5e3

module
public import Definitions.hex_bd.hex_41.Def_SemigroupBetti_Partition
public import Definitions.hex_56.hex_26.Def_SemigroupBetti_Identities
public import Theorems.hex_d9.hex_74.Thm_SemigroupBetti_GenData_dg_pos
public import Theorems.hex_93.hex_9e.Thm_SemigroupBetti_GenData_dg_mul_p_add_q

set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
namespace SemigroupBetti.GenData
theorem _root_.solution : G.p + G.q = (G.s + G.t) / G.dg := by
  rw [← G.dg_mul_p_add_q, Nat.mul_div_cancel_left _ G.dg_pos]
end SemigroupBetti.GenData
