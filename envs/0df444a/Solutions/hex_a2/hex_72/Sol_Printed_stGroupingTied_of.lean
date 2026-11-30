-- Prove2me | solution 1 for Printed.stGroupingTied_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:14:15.710479+00:00
-- url     : https://prove2.me/submissions/667a5a91-ff79-4f25-974a-0edfdadc01c4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_cc.hex_62.Def_Printed_GroupingProcs
import Definitions.hex_51.hex_ef.Def_Printed_GroupingRun
import Definitions.hex_c3.hex_13.Def_Printed_GroupingPoly
import Mathlib.Tactic
import Definitions.hex_37.hex_16.Def_Printed_Grouping
import Theorems.hex_3f.hex_05.Thm_Printed_stEntryCost
import Theorems.hex_8e.hex_3b.Thm_Printed_stGroupingTiedOf
import Theorems.hex_5f.hex_4f.Thm_QueryMachines_stSubst


set_option autoImplicit false
section
section
open Printed
open QueryMachines
namespace Printed
theorem _root_.solution (hS : Eight.ViaGrouping.StSearch) (hStops : Exits.StSearchStops) (hV : Value.StValueEqualsZ) : StGroupingTied := stGroupingTiedOf hS hStops stEntryCost hV stSubst
end Printed
