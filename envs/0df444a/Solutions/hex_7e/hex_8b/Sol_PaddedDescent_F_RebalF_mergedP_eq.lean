-- Prove2me | solution 1 for PaddedDescent.F.RebalF.mergedP_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:23:18.139882+00:00
-- url     : https://prove2.me/submissions/184af62c-ba53-4c97-8591-4c44436293d0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_77.hex_85.Def_Groundwork_Net_Net
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Theorems.hex_79.hex_0d.Thm_PaddedDescent_F_RebalF_mergedM_halts
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_14.hex_c0.Thm_Groundwork_Prog_NetE_mergedM_runs
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_72.hex_8e.Thm_Groundwork_Stepped_Runs_unique
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.RebalF
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Stepped Finset
variable {C : Type}
namespace PaddedDescent.F.RebalF
theorem _root_.solution {K g : ℕ} {F : FNet C} {c : C} {N : Network (Fin g) (List Bool) (List Bool)} {P B : ℕ}
    (hN : F.toP.Presents c N 0 0) (hS : N.Sized P B) (x β m : ℕ)
    (hm : ∀ G < K, (members K g x G).length ≤ m)
    (hβ : ∀ G < K, ∀ G' < K, G ≠ G' → lbLen K g F.toP c x G G' ≤ β)
    (G : Fin K) (θ : Fin K → List Bool) (hθ : ∀ G', G' ≠ G → (θ G').length = β) (hG : θ G = []) :
    mergedP K g F ((c, x), (G.val, List.ofFn θ)) = mergedVal K g F.toP N ((c, x), (G.val, List.ofFn θ)) := by
  let _ : HasSize C := ⟨fun _ => 0⟩
  obtain ⟨T, S, h⟩ := mergedM_halts K g F ((c, x), (G.val, List.ofFn θ))
  exact h.unique (mergedM_runs K g F.toP (hN.mono (Nat.zero_le 1) le_rfl) hS le_rfl x β m hm hβ G θ hθ hG)
end PaddedDescent.F.RebalF
