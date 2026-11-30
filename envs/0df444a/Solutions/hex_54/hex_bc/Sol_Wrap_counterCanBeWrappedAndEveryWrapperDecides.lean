-- Prove2me | solution 1 for Wrap.counterCanBeWrappedAndEveryWrapperDecides
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:08:23.562065+00:00
-- url     : https://prove2.me/submissions/a9bbc5ef-04df-46e4-a69c-40104f24d430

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
import Theorems.hex_56.hex_08.Thm_Wrap_everyMachineCanBeWrapped
import Theorems.hex_db.hex_c5.Thm_Wrap_everyWrapperOfACounterDecidesEveryDelta
import Theorems.hex_f8.hex_22.Thm_Wrap_everyWrapperOfACounterDecidesAtRateInN
import Theorems.hex_fe.hex_f3.Thm_Wrap_lastStepsArePolynomialTime
import Theorems.hex_fd.hex_04.Thm_Wrap_frontEndExists


set_option autoImplicit false
section
section
open Wrap
open Turing Groundwork
open scoped NNReal
namespace Wrap
theorem _root_.solution : CounterCanBeWrappedAndEveryWrapperDecides := fun M C hfin hM =>
  let ⟨pre, hpre⟩ := frontEndExists
  let ⟨N, q, hN, hW⟩ := everyMachineCanBeWrapped M hfin pre someBit hpre.1 lastStepsArePolynomialTime.2
  ⟨⟨pre, N, q, hpre, hN, hW⟩, fun pre' hpre' N' q' hW' =>
    ⟨everyWrapperOfACounterDecidesEveryDelta pre' hpre' M C hM N' q' hW', everyWrapperOfACounterDecidesAtRateInN pre' hpre' M C hM N' q' hW'⟩⟩
end Wrap
