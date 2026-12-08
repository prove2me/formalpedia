-- Prove2me | solution 3 for SizeCircuit.addValue_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:08.723609+00:00
-- url     : https://prove2.me/submissions/f6490229-d6f5-47b0-8a2d-d23c7ee9bf74

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
theorem solution (v : ℕ → Bool) (cur nxt dig : List ℕ) (K : List GateD) :
    addValue v (cur, nxt, dig, K) = ofWord (dig.map v) + 2 ^ dig.length * (onesAmong v cur + 2 * onesAmong v nxt) := by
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
  | (try unfold addValue; try unfold cur; try unfold nxt; first | rfl | omega | ring | norm_num | simp_all | grind)
