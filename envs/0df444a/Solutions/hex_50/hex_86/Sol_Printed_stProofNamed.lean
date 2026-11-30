-- Prove2me | solution 1 for Printed.stProofNamed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:11:04.842422+00:00
-- url     : https://prove2.me/submissions/4419bcdc-5ef5-4a91-9ccd-70cbdfef885c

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
import Theorems.hex_f4.hex_fc.Thm_Printed_stGroupingTied
import Theorems.hex_83.hex_6b.Thm_Printed_stGroupingPoly
import Theorems.hex_15.hex_7f.Thm_Printed_stOnProcedures
import Theorems.hex_a2.hex_e2.Thm_Printed_stProofNamed_of
import Theorems.hex_9c.hex_8e.Thm_Suffices_stSuffices


set_option autoImplicit false
section
section
open Printed
namespace Printed
theorem _root_.solution : StProofNamed := stProofNamed_of Suffices.stSuffices stGroupingTied stGroupingPoly stOnProcedures
end Printed
