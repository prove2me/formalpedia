-- Prove2me | solution 2 for RecursionToBound.DeltaOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:56:52.553576+00:00
-- url     : https://prove2.me/submissions/626dbc25-3b60-4cd9-964a-ab4d7ebbb384

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open RecursionToBound
open Finset SparsificationLemma
theorem solution (n : ℕ) (Φ : Groundwork.Sparsify.PFml) : SparsificationLemma.StepSparsify.DeltaOf n Φ = max 2 (((List.range n).map (occN Φ)).foldr max 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
