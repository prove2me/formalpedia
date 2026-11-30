-- Prove2me | solution 1 for ExplicitCost.recursionCountedUpTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:04:19.677064+00:00
-- url     : https://prove2.me/submissions/c1d58f4b-dcb0-45ef-802a-c0507c7b3cd1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_6d.Def_CountedRecursion_Base
import Definitions.hex_2b.hex_10.Def_CountedRecursion_BothNetworks
import Definitions.hex_63.hex_67.Def_CountedRecursion_ChildIsGood
import Definitions.hex_38.hex_5c.Def_CountedRecursion_ProcedureCost
import Definitions.hex_9d.hex_d0.Def_CountedRecursion_SolverStep
import Definitions.hex_3f.hex_f5.Def_CountedRecursion_Meets
import Definitions.hex_01.hex_2f.Def_CountedRecursion_Expansion
import Definitions.hex_5d.hex_62.Def_CountedRecursion_Totals
import Definitions.hex_33.hex_74.Def_CountedRecursion_CaseTwo
import Definitions.hex_9a.hex_60.Def_CountedRecursion_LabelCrude
import Definitions.hex_86.hex_3b.Def_CountedRecursion_TotalCount
import Definitions.hex_3a.hex_33.Def_CountedRecursion_TotalRoom
import Definitions.hex_9f.hex_ac.Def_CountedRecursion_RoomWithin
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Definitions.hex_3e.hex_15.Def_CountedRecursion_PolyAll
import Definitions.hex_5f.hex_2f.Def_CountedRecursion_EndCounted
import Definitions.hex_08.hex_2f.Def_CountedRecursion_EndPlugged
import Definitions.hex_d1.hex_34.Def_CountedRecursion_EndSolves
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_29.hex_05.Def_Tower_TowerRuns
import Definitions.hex_b7.hex_0a.Def_PiecesCounted_Oracle
import Definitions.hex_ee.hex_c0.Def_PiecesCounted_Assume
import Definitions.hex_26.hex_d4.Def_CountedRecursion_Main
import Theorems.hex_63.hex_19.Thm_ExplicitCost_recursionMeets
import Theorems.hex_5e.hex_fa.Thm_ExplicitCost_recursionCountedUpToFrom
import Theorems.hex_f1.hex_e3.Thm_ExplicitCost_totalCount
import Theorems.hex_45.hex_2a.Thm_ExplicitCost_totalRoom
import Theorems.hex_5c.hex_1e.Thm_QueryMachines_Tower_towerRuns


set_option autoImplicit false
section
section
open ExplicitCost
open QueryMachines
namespace ExplicitCost
theorem _root_.solution : RecursionCountedUpTo := recursionCountedUpToFrom recursionMeets totalCount totalRoom Tower.towerRuns
end ExplicitCost
