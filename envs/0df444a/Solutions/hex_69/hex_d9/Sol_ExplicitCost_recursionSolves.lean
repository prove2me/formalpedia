-- Prove2me | solution 1 for ExplicitCost.recursionSolves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:30:44.220552+00:00
-- url     : https://prove2.me/submissions/e14cbd2d-3558-4b03-b0f8-4a0bc716a14c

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
import Theorems.hex_8d.hex_8f.Thm_ExplicitCost_recursionPlugged
import Theorems.hex_de.hex_d6.Thm_ExplicitCost_readAsRuns
import Theorems.hex_19.hex_89.Thm_ExplicitCost_recursionSolvesFrom
import Theorems.hex_df.hex_cd.Thm_ExplicitCost_recursionWithPoly
import Theorems.hex_41.hex_c6.Thm_ExplicitCost_roomIsWithinTheBound


set_option autoImplicit false
section
section
open ExplicitCost
open QueryMachines
namespace ExplicitCost
theorem _root_.solution : RecursionSolves := recursionSolvesFrom recursionPlugged roomIsWithinTheBound readAsRuns recursionWithPoly
end ExplicitCost
