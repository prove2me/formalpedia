-- Prove2me | solution 3 for Eight.Width.splitClause_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:57.123967+00:00
-- url     : https://prove2.me/submissions/8a10bd1f-a0b8-4638-8f36-408ccda407a4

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
theorem solution (C : List (V × Bool)) : splitClause [] C = [C] := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
