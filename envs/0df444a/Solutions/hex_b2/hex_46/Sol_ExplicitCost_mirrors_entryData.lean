-- Prove2me | solution 1 for ExplicitCost.mirrors_entryData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:19:31.8148+00:00
-- url     : https://prove2.me/submissions/beae6efd-1dbf-4c91-bd44-16a119051a84

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_76.hex_95.Def_ExplicitCost_Mirror
import Mathlib.Tactic
import Definitions.hex_1e.hex_c7.Def_ExplicitCost_SameRuns
import Theorems.hex_5d.hex_2f.Thm_ExplicitCost_size_widen
import Theorems.hex_ee.hex_7f.Thm_P2M_ExplicitCost_size_widen__a57a929d61ba
import Theorems.hex_ee.hex_1d.Thm_ExplicitCost_nPairs_widen
import Theorems.hex_1d.hex_51.Thm_ExplicitCost_nStates_widen
import Theorems.hex_bc.hex_40.Thm_ExplicitCost_validB_widen
import Theorems.hex_08.hex_c8.Thm_ExplicitCost_mirrors_termData
import Theorems.hex_f8.hex_0b.Thm_ExplicitCost_Mirrors_ite
import Theorems.hex_10.hex_e3.Thm_ExplicitCost_Mirrors_mono
import Theorems.hex_cf.hex_9d.Thm_ExplicitCost_Mirrors_prodRange
import Theorems.hex_71.hex_9b.Thm_ExplicitCost_Mirrors_sumRange
import Theorems.hex_70.hex_73.Thm_ExplicitCost_mirrors_const
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono


set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
variable (K g : ℕ)
namespace ExplicitCost
theorem _root_.solution : Mirrors (tableQ K g asked) entryData (widen K g) (4 * (2 * K + 2 * g + 2)) :=
  Mirrors.ite
    (Mirrors.sumRange (d₁ := 3 * (2 * K + 2 * g + 2))
      (Mirrors.prodRange (mirrors_termData K g) (nPairs_widen K g) (size_widen₁ K g) (by omega))
      (nStates_widen K g) (fun u => (size_widen K g u).le) (by omega))
    ((mirrors_const 0 fun u => (size_widen K g u).le).mono (by omega)) (validB_widen K g)
end ExplicitCost
