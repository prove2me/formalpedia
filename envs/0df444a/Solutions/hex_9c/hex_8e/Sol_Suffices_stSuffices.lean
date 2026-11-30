-- Prove2me | solution 1 for Suffices.stSuffices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:25:12.370072+00:00
-- url     : https://prove2.me/submissions/076ca0d8-419f-4963-ab91-9bd0ec0eb1d7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b4.hex_9f.Def_Suffices_Loop
import Definitions.hex_d9.hex_76.Def_Suffices_Total
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Theorems.hex_ad.hex_49.Thm_Suffices_stSufficesOf
import Theorems.hex_8c.hex_79.Thm_Exits_stFoldUntilPoly
import Theorems.hex_a0.hex_b9.Thm_Suffices_stLoopRuns
import Theorems.hex_82.hex_18.Thm_Suffices_stTotal


set_option autoImplicit false
section
section
open Suffices
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat Paper SparsificationLemma Enumerate Exits
namespace Suffices
theorem _root_.solution : StSuffices := stSufficesOf stLoopRuns stTotal stFoldUntilPoly
end Suffices
