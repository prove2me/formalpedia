-- Prove2me | solution 3 for SizeCircuit.addStep_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:48.426082+00:00
-- url     : https://prove2.me/submissions/e45c5c40-450d-4abe-9327-7a11b5d0e83d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
theorem solution (n a : ℕ) (nxt dig : List ℕ) (K : List GateD) : addStep n ([a], nxt, dig, K) = (nxt, [], dig ++ [a], K) := by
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
  | (try unfold addStep; try unfold nxt; try unfold dig; first | rfl | simp_all | ring | omega | grind | aesop)
