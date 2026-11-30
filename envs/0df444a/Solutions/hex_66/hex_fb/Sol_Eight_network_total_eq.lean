-- Prove2me | solution 1 for Eight.network_total_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:04:01.073241+00:00
-- url     : https://prove2.me/submissions/ae67e16b-0c2f-492c-a9f8-66b5cec9f8c8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3c.hex_0a.Def_Eight_SecProof_NetworkDefs
import Definitions.hex_55.hex_ce.Def_SingleBitPieces_SecProof_Cost
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Mathlib.Tactic
import Definitions.hex_e3.hex_df.Def_Eight_SecProof_Network
import Theorems.hex_bb.hex_8a.Thm_Eight_U_net_eq
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_fd.hex_09.Thm_Groundwork_Prog_Count_U_wordNet
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open Eight
open Finset Groundwork Groundwork.Prog Groundwork.SatNet Paper
namespace Eight
theorem _root_.solution {g : ℕ} (hg : 0 < g) (Φ : Formula) : (networkOf g Φ).U = 2 * #{t ∈ tests g Φ | t.1.1 ≠ t.2.1} := by
  rw [Count.U_wordNet hg]
  exact U_net_eq
end Eight
