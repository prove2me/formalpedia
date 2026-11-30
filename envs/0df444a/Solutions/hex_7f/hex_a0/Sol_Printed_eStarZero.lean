-- Prove2me | solution 1 for Printed.eStarZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:44:28.204655+00:00
-- url     : https://prove2.me/submissions/fc88d397-6cf0-422e-b018-4f4a5198f30a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_51.hex_75.Def_Printed_Proof
import Definitions.hex_95.hex_10.Def_Printed_LevelFrom
import Definitions.hex_37.hex_16.Def_Printed_Grouping
import Definitions.hex_2f.hex_9b.Def_Variance_Grouping
import Definitions.hex_38.hex_15.Def_Exits_End
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Theorems.hex_8e.hex_6d.Thm_Printed_levelProposition
import Theorems.hex_42.hex_15.Thm_Printed_eStarZero_of


set_option autoImplicit false
section
section
open Printed
namespace Printed
theorem _root_.solution : EStarZero := eStarZero_of levelProposition
end Printed
