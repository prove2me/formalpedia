-- Prove2me | solution 1 for FromPrinted.Consequences.circuitsFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:58:07.436169+00:00
-- url     : https://prove2.me/submissions/b4bf46b6-a194-45e0-8746-266d7b130416

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d8.hex_60.Def_FromPrinted_GraphDefs
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Definitions.hex_26.hex_72.Def_FromPrinted_Sets
import Definitions.hex_fe.hex_6b.Def_FromPrinted_Dom
import Definitions.hex_64.hex_1e.Def_Consequences_Main
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_f8.hex_c5.Def_SplitCount_Sizes
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Mathlib.Tactic
import Definitions.hex_00.hex_96.Def_FromPrinted_Circuits
import Theorems.hex_a6.hex_b7.Thm_CircuitLowerBound_corCircuits_of
import Theorems.hex_02.hex_d3.Thm_Eight_ViaGrouping_corCircuitsInf_of
import Theorems.hex_8a.hex_9f.Thm_Eight_ViaGrouping_corCircuits_of
import Theorems.hex_ae.hex_51.Thm_Eight_ViaGrouping_stEngine_of
import Theorems.hex_8b.hex_66.Thm_P2M_CircuitLowerBound_corCircuits__of_9b88f614dd99
import Theorems.hex_16.hex_e1.Thm_P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e


set_option autoImplicit false
section
section
open Consequences
open FromPrinted FromPrinted.Consequences
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight Eight.ViaGrouping FromPrinted.SplitCount Turing
namespace FromPrinted.Consequences
theorem _root_.solution (h : EngineCounts ENGINEsplit) : Circuits :=
  ⟨corCircuits_of (stEngine_of h), corCircuits'_of (stEngine_of h), corCircuitsInf_of (stEngine_of h)⟩
end FromPrinted.Consequences
