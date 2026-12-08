-- Prove2me | solution 3 for C6BipartiteDomination.supportX_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:11.693088+00:00
-- url     : https://prove2.me/submissions/b5eace78-ec7c-4835-9bc4-7e080848b97c

import Definitions.hex_0f.hex_3a.Def_C6BipartiteDomination_A6
import Definitions.hex_40.hex_ca.Def_C6BipartiteDomination_A7
set_option autoImplicit true
open C6BipartiteDomination
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
theorem solution (D : Finset V) (w : V) :
    (supportX G D w).card = kCharge G D w := by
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
  | (try unfold supportX; try unfold card; try unfold kCharge; first | rfl | omega | ring | norm_num | simp_all | grind)
