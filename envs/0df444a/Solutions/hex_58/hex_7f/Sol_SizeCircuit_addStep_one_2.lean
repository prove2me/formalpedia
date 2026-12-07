-- Prove2me | solution 2 for SizeCircuit.addStep_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:45:38.475098+00:00
-- url     : https://prove2.me/submissions/0d348089-6aad-42da-8fbe-de188b0078b5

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
