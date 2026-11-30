-- Prove2me | solution 1 for Value.stValueEqualsZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:07:09.690896+00:00
-- url     : https://prove2.me/submissions/8269cf87-6528-45c8-89ea-d30b13d250b6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_d2.Def_Value_Clique
import Definitions.hex_35.hex_e5.Def_Value_Joint
import Definitions.hex_04.hex_fc.Def_Value_End
import Theorems.hex_5a.hex_5d.Thm_Value_stValueEqualsZOf
import Theorems.hex_e5.hex_68.Thm_Value_stCliqueValue
import Theorems.hex_fb.hex_5e.Thm_Value_stJointSum
import Theorems.hex_d8.hex_f1.Thm_Value_stSumOut


set_option autoImplicit false
section
section
open Value
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Finset Eight.SecNetworks Eight.ViaGrouping
namespace Value
theorem _root_.solution : StValueEqualsZ := stValueEqualsZOf stCliqueValue stJointSum stSumOut
end Value
