-- Prove2me | solution 1 for ExplicitCost.askList_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:48:11.092787+00:00
-- url     : https://prove2.me/submissions/8709d823-2ed2-4fb1-a81f-cb60b2ec81dd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_47.Def_CountedRecursion_SolverDefs
import Definitions.hex_11.hex_bb.Def_CountedRecursion_Within
import Mathlib.Tactic
import Definitions.hex_07.hex_20.Def_CountedRecursion_SolverStages
import Theorems.hex_a0.hex_3a.Thm_ExplicitCost_mapOut_within
import Theorems.hex_1a.hex_7f.Thm_ExplicitCost_query_within


set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork QueryMachines Printed
variable {Q α : Type}
namespace ExplicitCost
theorem _root_.solution [HasSize α] {h : α → Q} {O : Q → Option Ans} {w : Q → ℕ} {a : α} {v : Ans} (hv : O (h a) = some v) : (askList h).Within O w a (w (h a)) (max (size a) (size v) + 1) (asList v) :=
  mapOut_within (query_within hv)
end ExplicitCost
