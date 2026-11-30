-- Prove2me | solution 1 for Paper.achievable_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T20:02:55.955557+00:00
-- url     : https://prove2.me/submissions/577dbca0-3fa9-44b9-9000-5e706c04181d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_db.hex_a9.Def_Paper_SecNetworks_Model
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_64.hex_84.Def_Paper_SecNetworks_Networks
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_72.hex_4b.Thm_Groundwork_Prog_bruteE_correct
import Theorems.hex_3f.hex_3e.Thm_Groundwork_Prog_bruteE_keeps
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open Paper
open Groundwork Groundwork.Prog Finset
namespace Paper
theorem _root_.solution (K : ℕ) : Achievable K (1 / 2) := ⟨bruteE K, bruteE_keeps K, bruteE_correct K⟩
end Paper
