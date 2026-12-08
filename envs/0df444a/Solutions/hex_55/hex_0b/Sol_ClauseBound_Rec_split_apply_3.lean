-- Prove2me | solution 3 for ClauseBound.Rec.split_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:44.953487+00:00
-- url     : https://prove2.me/submissions/d66a207c-1c8f-482b-9ded-a25015ed553c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_92.hex_d8.Def_ClauseBound_Rec_Blocks
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Rec
open Finset Polynomial Pieces
variable {n h : ℕ}
theorem solution (hh : 1 ≤ h) (β : Lab n) (b : Fin (nblk n h)) (k : {k : Fin n // k.val / h = b.val}) :
    split hh β b k = β k.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold split; first | rfl | simp_all | ring | omega | grind | aesop)
