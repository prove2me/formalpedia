-- Prove2me | solution 1 for RecursionToBound.DeltaOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:58:59.527351+00:00
-- url     : https://prove2.me/submissions/fa82b1bd-0c2c-41d0-ae4f-5c1923f6ad44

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
import Theorems.hex_1b.hex_68.Thm_RecursionToBound_sup_toFinset_eq
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open RecursionToBound
open Finset SparsificationLemma
namespace RecursionToBound
theorem _root_.solution (n : ℕ) (Φ : Groundwork.Sparsify.PFml) : SparsificationLemma.StepSparsify.DeltaOf n Φ = max 2 (((List.range n).map (occN Φ)).foldr max 0) := by
  rw [SparsificationLemma.StepSparsify.DeltaOf, ← List.toFinset_range, sup_toFinset_eq]
end RecursionToBound
