-- Prove2me | solution 1 for CountedRoute.boundInMHolds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:01:02.211022+00:00
-- url     : https://prove2.me/submissions/936355ec-8d30-4945-b5ff-14209ac10715

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e2.hex_dd.Def_CountedRoute_Defs
import Definitions.hex_e1.hex_57.Def_ThmVariables_PartA
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
import Definitions.hex_14.hex_dd.Def_CountedInstance_Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_06.hex_d4.Def_CountedRoute_Main
import Theorems.hex_ee.hex_a6.Thm_CountedRoute_closedStatementsFrom
import Theorems.hex_f8.hex_b8.Thm_CountedRoute_onTheCountedRecursion

set_option autoImplicit false
section
section
open CountedRoute
open Turing Groundwork PaddedDescent.F ClauseBound.Alg QueryMachines QueryMachines.Bridge Printed CliqueLevels MainTheoremForms PairsToBound MainRoute NamesInOrder
open Sat3 (CNF)
namespace CountedRoute
theorem _root_.solution : BoundInMHolds := (closedStatementsFrom onTheCountedRecursion).2.2.2
end CountedRoute
