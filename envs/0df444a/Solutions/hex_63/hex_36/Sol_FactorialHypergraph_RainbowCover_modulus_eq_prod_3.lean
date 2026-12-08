-- Prove2me | solution 3 for FactorialHypergraph.RainbowCover.modulus_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:34.170484+00:00
-- url     : https://prove2.me/submissions/f9629871-1fb4-4bfa-99df-bd473715842f

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
theorem solution (C : RainbowCover L) : C.modulus = ∏ q ∈ C.Q, q := by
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
  | (try unfold C.modulus; try unfold C.Q; first | rfl | ring | abel | norm_num | simp_all | grind)
