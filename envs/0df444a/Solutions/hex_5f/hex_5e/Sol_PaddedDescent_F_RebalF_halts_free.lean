-- Prove2me | solution 1 for PaddedDescent.F.RebalF.halts_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:07:55.637906+00:00
-- url     : https://prove2.me/submissions/0cb0f4ff-c1b3-4ab6-99ea-50c5550c753a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_77.hex_85.Def_Groundwork_Net_Net
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Theorems.hex_00.hex_12.Thm_PaddedDescent_F_RebalF_freeM_runs
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.RebalF
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Stepped Finset
variable {α β : Type}
namespace PaddedDescent.F.RebalF
theorem _root_.solution {γ : Type} (q : α → γ) (f : γ → β) (a : α) : Halts (mapIn q (freeM f)) a (f (q a)) :=
  ⟨_, _, mapIn_runs (freeM_runs f (q a))⟩
end PaddedDescent.F.RebalF
