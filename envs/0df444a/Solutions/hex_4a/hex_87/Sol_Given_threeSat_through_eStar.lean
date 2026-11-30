-- Prove2me | solution 1 for Given.threeSat_through_eStar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:10:05.852004+00:00
-- url     : https://prove2.me/submissions/7c6e3706-a51a-4093-b7fd-ca420a87067a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_37.Def_Given_Level
import Mathlib.Tactic
import Definitions.hex_43.hex_1a.Def_Given_End
import Theorems.hex_67.hex_85.Thm_Given_stEveryEta
import Theorems.hex_37.hex_39.Thm_Given_stProofNamed
import Theorems.hex_25.hex_54.Thm_Enumerate_stEnumeration
import Theorems.hex_12.hex_e7.Thm_Exits_stProofNamed
import Theorems.hex_e6.hex_a0.Thm_Printed_stEveryEta
import Theorems.hex_50.hex_86.Thm_Printed_stProofNamed
import Theorems.hex_03.hex_25.Thm_Printed_threeSat_through_eStar_of


set_option autoImplicit false
section
section
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Given
theorem _root_.solution : Sat3.ThmEveryDelta := threeSat_through_eStar_of stEveryEta Enumerate.stEnumeration stProofNamed
end Given
