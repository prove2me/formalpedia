-- Prove2me | solution 1 for Given.levelProposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:48:30.842719+00:00
-- url     : https://prove2.me/submissions/b676013a-ac24-4953-9962-46ff87abdbf3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_37.Def_Given_Level
import Mathlib.Tactic
import Definitions.hex_43.hex_1a.Def_Given_End
import Theorems.hex_a5.hex_fe.Thm_Given_stLevelPoly
import Theorems.hex_37.hex_1f.Thm_Given_stLevelTied
import Theorems.hex_4b.hex_c2.Thm_Printed_levelProposition_of
import Theorems.hex_02.hex_a6.Thm_Printed_stLevelPoly
import Theorems.hex_5f.hex_c2.Thm_Printed_stLevelTied


set_option autoImplicit false
section
section
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Given
theorem _root_.solution : LevelProposition := levelProposition_of stLevelTied stLevelPoly
end Given
