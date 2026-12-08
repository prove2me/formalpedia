-- Prove2me | solution 2 for Eight.Width.widthReduce_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:51:40.322279+00:00
-- url     : https://prove2.me/submissions/04471c01-0c63-45f0-96ee-59992c247dc7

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
variable {n : ℕ}
theorem solution (φ : CNF n) : widthReduce φ = (splitAll (freshFin n (numFresh φ)) (lift (numFresh φ) φ)).dedup := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
