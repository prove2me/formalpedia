-- Prove2me | solution 1 for NamesInOrder.onEverySolver
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T13:01:55.927496+00:00
-- url     : https://prove2.me/submissions/f3aca0b0-591f-4e93-9c79-bbef39458139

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
import Theorems.hex_22.hex_84.Thm_NamesInOrder_everyDirectAlternationMeetsTheBound
import Theorems.hex_a9.hex_05.Thm_MainRoute_bothBoundsOnEverySolver
import Theorems.hex_00.hex_9a.Thm_NamesInOrder_boundInMWithoutThePolynomial
import Theorems.hex_6b.hex_14.Thm_NamesInOrder_onEverySolver_of


set_option autoImplicit false
section
section
open NamesInOrder
open MainRoute PairsToBound
namespace NamesInOrder
theorem _root_.solution : OnEverySolver := onEverySolver_of bothBoundsOnEverySolver boundInMWithoutThePolynomial everyDirectAlternationMeetsTheBound
end NamesInOrder
