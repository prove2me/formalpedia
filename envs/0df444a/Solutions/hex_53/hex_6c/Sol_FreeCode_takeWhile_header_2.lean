-- Prove2me | solution 2 for FreeCode.takeWhile_header
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:55.544408+00:00
-- url     : https://prove2.me/submissions/6e243c05-e607-4147-bd99-10b6ada6173a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Mathlib.Tactic
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Theorems.hex_2a.hex_9e.Thm_Groundwork_Decode_takeWhile_header
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
attribute [local fun_prop] Groundwork.PolyT.takeWhile


set_option autoImplicit false
section
section
section
open FreeCode
open Groundwork Groundwork.Prog Groundwork.Decode
open Sat3 (Lit CNF slot)
theorem solution (n : ℕ) (l : List Bool) : (List.replicate n true ++ false :: l).takeWhile id = List.replicate n true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
