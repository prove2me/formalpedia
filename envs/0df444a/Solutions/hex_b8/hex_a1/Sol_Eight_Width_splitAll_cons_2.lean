-- Prove2me | solution 2 for Eight.Width.splitAll_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:25:27.421475+00:00
-- url     : https://prove2.me/submissions/d8b8dff1-283c-4e2c-8eba-0ca7669838ca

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
