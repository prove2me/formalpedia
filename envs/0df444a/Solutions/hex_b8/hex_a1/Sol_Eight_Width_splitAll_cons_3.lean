-- Prove2me | solution 3 for Eight.Width.splitAll_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:56:23.845066+00:00
-- url     : https://prove2.me/submissions/ffe6b66e-730b-454b-85ae-8be94e91c7b1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_5a.Def_Eight_Cor_WidthDefs
import Mathlib.Tactic
import Definitions.hex_4c.hex_46.Def_Eight_Cor_Width
set_option autoImplicit false
section
section
open Eight Eight.Width
open Sat3 (Lit CNF)
variable {V : Type}
theorem solution (ys : List V) (C : List (V × Bool)) (φ : List (List (V × Bool))) :
    splitAll ys (C :: φ) = splitClause (ys.take (C.length - 3)) C ++ splitAll (ys.drop (C.length - 3)) φ := by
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
  | (try unfold splitClause; try unfold ys.take; try unfold C.length; first | rfl | ring | abel | norm_num | simp_all | grind)
