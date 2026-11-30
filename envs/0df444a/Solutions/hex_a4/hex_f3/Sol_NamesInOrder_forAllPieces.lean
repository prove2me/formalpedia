-- Prove2me | solution 1 for NamesInOrder.forAllPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T13:19:18.332562+00:00
-- url     : https://prove2.me/submissions/fd4784ac-0f17-4daa-b8f1-3a315a56fd0f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_bc.hex_88.Def_NamesInOrder_Arith
import Definitions.hex_06.hex_cb.Def_NamesInOrder_Chain
import Definitions.hex_4e.hex_c7.Def_NamesInOrder_General
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Theorems.hex_96.hex_80.Thm_NamesInOrder_onEverySolver
import Theorems.hex_23.hex_0c.Thm_NamesInOrder_forAllPieces_of
import Theorems.hex_4e.hex_b0.Thm_PairsToBound_thePairsSatisfyTheHypothesis
import Theorems.hex_f8.hex_1f.Thm_PairsToBound_thetaOfThePairs


set_option autoImplicit false
section
section
open NamesInOrder
open MainRoute PairsToBound
namespace NamesInOrder
theorem _root_.solution : ForAllPieces := forAllPieces_of onEverySolver thePairsSatisfyTheHypothesis thetaOfThePairs
end NamesInOrder
