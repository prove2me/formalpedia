-- Prove2me | solution 1 for WidthK.Thresholds.two_le_bsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:13:03.247667+00:00
-- url     : https://prove2.me/submissions/55a1b860-bc5c-49f0-95ea-e47fd780fced

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Theorems.hex_f5.hex_3b.Thm_WidthK_Thresholds_bsum_eq
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open WidthK WidthK.Thresholds
open Finset
namespace WidthK.Thresholds
theorem _root_.solution (τ i : ℕ) : 2 ≤ bsum τ i := by rw [bsum_eq]; omega
end WidthK.Thresholds
