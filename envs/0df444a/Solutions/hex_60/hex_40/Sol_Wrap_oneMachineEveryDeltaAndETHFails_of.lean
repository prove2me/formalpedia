-- Prove2me | solution 1 for Wrap.oneMachineEveryDeltaAndETHFails_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:42:32.856905+00:00
-- url     : https://prove2.me/submissions/ca36d81b-f4fe-4b41-8e28-0ca3144be7ed

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_1f.Def_Wrap_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_48.hex_25.Def_VariableBound_Paper_Rename_End
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Theorems.hex_18.hex_09.Thm_WidthThree_ethFailsWording_of_subexpTM
import Theorems.hex_a0.hex_66.Thm_WidthThree_ethFails_of_subexpTM
import Theorems.hex_90.hex_e9.Thm_WidthThree_everyDeltaAMachineWording_of_subexpTM
import Theorems.hex_e3.hex_d8.Thm_WidthThree_everyDeltaAMachine_of_subexpTM


set_option autoImplicit false
section
section
open Wrap
open Turing Groundwork
open scoped NNReal
namespace Wrap
theorem _root_.solution {N : TM2ComputableAux Bool Bool} (hN : ∀ i, Finite (N.tm.Γ i)) (h : DecidesEveryDelta N) : OneMachineEveryDeltaAndETHFails :=
  have hs : Sat3.SubexpTM := ⟨N, hN, h⟩
  ⟨hs, WidthThree.everyDeltaAMachine_of_subexpTM hs, WidthThree.ethFails_of_subexpTM hs, WidthThree.everyDeltaAMachineWording_of_subexpTM hs, WidthThree.ethFailsWording_of_subexpTM hs⟩
end Wrap
