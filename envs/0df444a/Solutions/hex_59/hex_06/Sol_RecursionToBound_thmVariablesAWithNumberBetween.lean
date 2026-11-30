-- Prove2me | solution 1 for RecursionToBound.thmVariablesAWithNumberBetween
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:39:14.12227+00:00
-- url     : https://prove2.me/submissions/5127aeef-95ba-4f41-9940-a801096af71d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_43.hex_e9.Def_RecursionToBound_OneOutput
import Definitions.hex_5a.hex_5d.Def_RecursionToBound_Exponent
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
import Definitions.hex_f8.hex_0c.Def_RecursionToBound_Guard
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Definitions.hex_5a.hex_72.Def_RecursionToBound_Correct
import Definitions.hex_d5.hex_6a.Def_RecursionToBound_End
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Theorems.hex_40.hex_ed.Thm_RecursionToBound_thmVariablesAForEveryMachine
import Theorems.hex_d8.hex_3c.Thm_RecursionToBound_thmVariablesAWithNumberBetween_of


set_option autoImplicit false
section
section
open RecursionToBound
namespace RecursionToBound
theorem _root_.solution : ThmVariablesAWithNumberBetween := thmVariablesAWithNumberBetween_of thmVariablesAForEveryMachine
end RecursionToBound
