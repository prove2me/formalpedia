-- Prove2me | solution 1 for MainRoute.routeOnEverySolver
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:39:16.298354+00:00
-- url     : https://prove2.me/submissions/ae8e7689-4852-4536-9611-f59f1cf5a9d5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_32.hex_73.Def_MainRoute_GeneralDefs
import Definitions.hex_fe.hex_f8.Def_MainRoute_General
import Definitions.hex_7c.hex_3a.Def_MainRoute_GeneralInM
import Definitions.hex_f6.hex_cd.Def_MinOfBounds_Main
import Definitions.hex_8e.hex_c9.Def_MinOfBounds_Rename
import Definitions.hex_cd.hex_be.Def_MinOfBounds_Arith
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Theorems.hex_7d.hex_3b.Thm_MainRoute_routeOn_of
import Theorems.hex_f5.hex_dd.Thm_MinOfBounds_everyAlternationDecidesWithinMinBound
import Theorems.hex_0c.hex_42.Thm_MinOfBounds_everyAlternationMeetsMinBound
import Theorems.hex_aa.hex_a4.Thm_MinOfBounds_minBoundIsTheMainTheorem
import Theorems.hex_01.hex_14.Thm_MinOfBounds_renamingFrontEndExists
import Theorems.hex_8a.hex_b0.Thm_PairsToBound_everyChoiceMeetsThmVariablesB
import Theorems.hex_b3.hex_80.Thm_PairsToBound_everyExhaustiveMachineTriesAll
import Theorems.hex_8f.hex_ad.Thm_PairsToBound_exhaustiveMachineExists
import Theorems.hex_53.hex_6a.Thm_PairsToBound_frontEndAndTestExist
import Theorems.hex_40.hex_ed.Thm_RecursionToBound_thmVariablesAForEveryMachine


set_option autoImplicit false
section
section
open MainRoute
open MinOfBounds PairsToBound
namespace MainRoute
theorem _root_.solution : RouteOnEverySolver :=
  routeOn_of RecursionToBound.thmVariablesAForEveryMachine everyChoiceMeetsThmVariablesB everyExhaustiveMachineTriesAll frontEndAndTestExist exhaustiveMachineExists
    everyAlternationMeetsMinBound everyAlternationDecidesWithinMinBound renamingFrontEndExists minBoundIsTheMainTheorem
end MainRoute
