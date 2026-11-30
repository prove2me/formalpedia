-- Prove2me | solution 1 for ThmCount.stPadKeepsCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:13:37.760222+00:00
-- url     : https://prove2.me/submissions/dfb1e2c7-f5f6-4256-95c0-404ecd37d6c0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_ca.Def_ThmCount_Defs
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Mathlib.Tactic
import Definitions.hex_1c.hex_ce.Def_ThmCount_FrontEnd
import Theorems.hex_41.hex_88.Thm_ThmCount_numSat_pad4
import Theorems.hex_f4.hex_8e.Thm_ThmCount_dropFour_binary
import Theorems.hex_7e.hex_10.Thm_Wrap_pad4KeepsSatAndMeetsSideConditions


set_option autoImplicit false
section
section
section
open ThmCount
open Groundwork Groundwork.Decode
namespace ThmCount
theorem _root_.solution : StPadKeepsCount := fun n φ h =>
  ⟨(Wrap.pad4KeepsSatAndMeetsSideConditions n φ h).1, numSat_pad4 φ, by rw [dropFour_binary, numSat_pad4]⟩
end ThmCount
