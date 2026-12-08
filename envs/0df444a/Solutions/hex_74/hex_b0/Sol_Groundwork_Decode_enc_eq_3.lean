-- Prove2me | solution 3 for Groundwork.Decode.enc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:57.405473+00:00
-- url     : https://prove2.me/submissions/c68fc042-0f1e-4879-bf6f-7e08c8662108

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3
theorem solution {n : ℕ} (φ : CNF n) : enc φ = List.replicate n true ++ false :: (φ.map (blk n)).flatten := by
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
  | (try unfold map; try unfold blk; try unfold flatten; first | rfl | omega | ring | norm_num | simp_all | grind)
