-- Prove2me | solution 1 for ExplicitCost.countStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:37:04.122131+00:00
-- url     : https://prove2.me/submissions/7ba70e14-e7f5-4cee-92b7-d8a5d205260b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1c.hex_d7.Def_CountedRecursion_LevelBound
import Definitions.hex_eb.hex_1e.Def_GeneralPieces_Rec_Count
import Mathlib.Tactic
import Definitions.hex_72.hex_81.Def_CountedRecursion_CountStep
import Theorems.hex_18.hex_1a.Thm_ExplicitCost_countStepFrom
import Theorems.hex_7e.hex_f0.Thm_ExplicitCost_boundBelow
import Theorems.hex_36.hex_02.Thm_ExplicitCost_chainLabel
import Theorems.hex_45.hex_4f.Thm_ExplicitCost_partAPrinted


set_option autoImplicit false
section
section
open ExplicitCost
open Levels.Gen Printed QueryMachines
namespace ExplicitCost
theorem _root_.solution : CountStep := countStepFrom chainLabel boundBelow partAPrinted
end ExplicitCost
