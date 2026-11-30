-- Prove2me | solution 1 for ExplicitCost.groupingExplicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:09:17.980042+00:00
-- url     : https://prove2.me/submissions/2f971717-a9b2-45b9-8a6d-c2fa867f6087

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_85.hex_dd.Def_ExplicitCost_GroupingSearch
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_51.hex_ef.Def_Printed_GroupingRun
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Mathlib.Tactic
import Definitions.hex_e6.hex_48.Def_ExplicitCost_GroupingLemma
import Theorems.hex_d1.hex_98.Thm_ExplicitCost_groupingExplicitFrom
import Theorems.hex_92.hex_c3.Thm_AppRunningTime_groupingSizes
import Theorems.hex_98.hex_db.Thm_ExplicitCost_entryCostExplicit
import Theorems.hex_9d.hex_9a.Thm_ExplicitCost_groupingWithCall
import Theorems.hex_e5.hex_05.Thm_ExplicitCost_labelLengthIsL
import Theorems.hex_5f.hex_84.Thm_GeneralPieces_groupingSizes
import Theorems.hex_10.hex_3f.Thm_Printed_stMono
import Theorems.hex_51.hex_85.Thm_QueryMachines_stMono
import Theorems.hex_38.hex_04.Thm_QueryMachines_stSlowDown
import Theorems.hex_19.hex_55.Thm_QueryMachines_stSubstWithin


set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed Sizes
namespace ExplicitCost
theorem _root_.solution : GroupingExplicit :=
  groupingExplicitFrom groupingWithCall labelLengthIsL entryCostExplicit AppRunningTime.groupingSizes stMono stSlowDown stSubstWithin
end ExplicitCost
