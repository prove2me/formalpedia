-- Prove2me | solution 3 for PaddedDescent.Ytop_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:10.163645+00:00
-- url     : https://prove2.me/submissions/d5fc34ba-2c0f-4065-8539-b9e91365061a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_19.Def_PaddedDescent_Params
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_2d.hex_db.Def_PaddedDescent_Seq
set_option autoImplicit false
section
section
open PaddedDescent
theorem solution (s : ℕ) : Ytop s = gtop s ^ 2 := by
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
  | (try unfold Ytop; try unfold gtop; first | rfl | omega | ring | norm_num | simp_all | grind)
