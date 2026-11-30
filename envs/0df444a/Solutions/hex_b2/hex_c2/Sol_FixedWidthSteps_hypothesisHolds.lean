-- Prove2me | solution 1 for FixedWidthSteps.hypothesisHolds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:10:03.844801+00:00
-- url     : https://prove2.me/submissions/a298b7a3-e0b8-47f0-a3ac-3b288747117e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_1a.Def_FixedWidthSteps_Numbers
import Definitions.hex_bb.hex_80.Def_FixedWidthSteps_Small
import Definitions.hex_5e.hex_27.Def_FixedWidthSteps_Hypothesis
import Definitions.hex_b0.hex_68.Def_FixedWidthSteps_Choice
import Definitions.hex_7f.hex_30.Def_FixedWidthSteps_Sentence
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_3f.hex_64.Def_FixedWidthSteps_Main
import Theorems.hex_90.hex_43.Thm_FixedWidthSteps_chainOfInequalities
import Theorems.hex_6b.hex_17.Thm_FixedWidthSteps_hypothesisHoldsFrom
import Theorems.hex_81.hex_94.Thm_PairsToBound_theRecursionHasLevels


set_option autoImplicit false
section
section
open FixedWidthSteps
namespace FixedWidthSteps
theorem _root_.solution : HypothesisHolds := hypothesisHoldsFrom PairsToBound.theRecursionHasLevels chainOfInequalities
end FixedWidthSteps
