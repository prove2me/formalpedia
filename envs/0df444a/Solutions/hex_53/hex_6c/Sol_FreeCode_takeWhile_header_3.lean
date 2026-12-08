-- Prove2me | solution 3 for FreeCode.takeWhile_header
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:18.935744+00:00
-- url     : https://prove2.me/submissions/d2f8a820-9352-4de0-9657-3af727e6f283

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
  | (try unfold takeWhile; try unfold List.replicate; try unfold true; first | rfl | omega | ring | norm_num | simp_all | grind)
