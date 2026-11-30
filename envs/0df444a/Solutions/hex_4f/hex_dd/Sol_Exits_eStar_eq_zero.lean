-- Prove2me | solution 1 for Exits.eStar_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:32:23.945745+00:00
-- url     : https://prove2.me/submissions/a8409c62-3fc4-4bb6-8e98-2cf69e49b0f1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_71.hex_a3.Def_Exits_AlgDefs
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_25.hex_c5.Def_Exits_Grouping
import Definitions.hex_a0.hex_00.Def_Exits_Level
import Definitions.hex_40.hex_6f.Def_Exits_Count
import Definitions.hex_52.hex_21.Def_Exits_Decides
import Definitions.hex_2f.hex_9b.Def_Variance_Grouping
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_6e.hex_32.Def_Enumerate_Named
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Definitions.hex_4c.hex_e9.Def_Eight_ViaGrouping_Table
import Definitions.hex_38.hex_15.Def_Exits_End
import Theorems.hex_06.hex_09.Thm_Exits_stLevelAchievable
import Theorems.hex_4b.hex_6a.Thm_Exits_stEStarOf


set_option autoImplicit false
section
section
open Exits
open Paper Eight
namespace Exits
theorem _root_.solution : eStar = 0 := stEStarOf stLevelAchievable
end Exits
