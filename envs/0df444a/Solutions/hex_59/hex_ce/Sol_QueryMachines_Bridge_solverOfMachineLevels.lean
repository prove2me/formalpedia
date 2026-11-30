-- Prove2me | solution 1 for QueryMachines.Bridge.solverOfMachineLevels
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:03:53.203198+00:00
-- url     : https://prove2.me/submissions/d8607ff1-7dd7-4f86-a511-cba0c5aa2744

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_14.hex_0a.Def_CountedToPadded_RunFor
import Definitions.hex_24.hex_f9.Def_CountedToPadded_TablesValue
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
import Definitions.hex_10.hex_56.Def_CountedToPadded_Pick
import Definitions.hex_98.hex_48.Def_CountedToPadded_SolverPoly
import Definitions.hex_4a.hex_eb.Def_CountedToPadded_Levels
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Theorems.hex_fc.hex_46.Thm_QueryMachines_Bridge_solverOfMachinePoly
import Theorems.hex_81.hex_e4.Thm_QueryMachines_Bridge_bitsOfTablesFacts
import Theorems.hex_bb.hex_e5.Thm_QueryMachines_Bridge_cutNumberFacts
import Theorems.hex_82.hex_a3.Thm_QueryMachines_Bridge_needIsSmall
import Theorems.hex_d8.hex_9f.Thm_QueryMachines_Bridge_needSuffices
import Theorems.hex_76.hex_2a.Thm_QueryMachines_Bridge_pickOfFacts
import Theorems.hex_b9.hex_7c.Thm_QueryMachines_Bridge_runForIsRight
import Theorems.hex_a0.hex_7f.Thm_QueryMachines_Bridge_solverOfMachineLevelsFrom
import Theorems.hex_1a.hex_32.Thm_QueryMachines_Bridge_tablesValue
import Theorems.hex_7e.hex_cc.Thm_QueryMachines_stPlug


set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge
namespace QueryMachines.Bridge
theorem _root_.solution : SolverOfMachineLevels :=
  solverOfMachineLevelsFrom stPlug runForIsRight tablesValue bitsOfTablesFacts cutNumberFacts needSuffices needIsSmall solverOfMachinePoly pickOfFacts
end QueryMachines.Bridge
