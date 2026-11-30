-- Prove2me | solution 1 for MainResults.ethIsFalse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:06:28.628359+00:00
-- url     : https://prove2.me/submissions/a95fcffd-d2d0-4632-90df-e38b26c7ed33

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_4a.Def_MainResults
import Definitions.hex_06.hex_d4.Def_CountedRoute_Main
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Definitions.hex_a0.hex_da.Def_Eth_16a5ce4_Solution_Definitions
import Theorems.hex_77.hex_c1.Thm_CountedRoute_mainTheoremHolds
import Theorems.hex_85.hex_19.Thm_NamesInOrder_generalFormFollowsAsPropositions
import Theorems.hex_47.hex_e6.Thm_NamesInOrder_mainTheoremHolds
import Theorems.hex_0a.hex_e4.Thm_Wrap_countingBoundImpliesFailureOfETH


set_option autoImplicit false

namespace MainResults
theorem _root_.solution : MainResults.ETHIsFalse := (Wrap.countingBoundImpliesFailureOfETH (NamesInOrder.generalFormFollowsAsPropositions CountedRoute.mainTheoremHolds)).2.2.1
end MainResults
