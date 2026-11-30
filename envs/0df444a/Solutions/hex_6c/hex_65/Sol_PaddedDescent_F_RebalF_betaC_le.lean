-- Prove2me | solution 1 for PaddedDescent.F.RebalF.betaC_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:12:34.423527+00:00
-- url     : https://prove2.me/submissions/bbc05009-d957-49f0-9a01-f8112e418bab

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_77.hex_85.Def_Groundwork_Net_Net
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Theorems.hex_c9.hex_46.Thm_Groundwork_Colouring_beta_le
import Theorems.hex_e5.hex_ef.Thm_Groundwork_Prog_NetE_Pc_le
import Theorems.hex_91.hex_e8.Thm_Groundwork_Prog_NetE_Uc_eq


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.RebalF
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Stepped Finset
variable {C : Type}
namespace PaddedDescent.F.RebalF
theorem _root_.solution {F : FNet C} {c : C} {K g : ℕ} {N : Network (Fin g) (List Bool) (List Bool)} {P B : ℕ}
    (hN : F.toP.Presents c N 0 0) (hS : N.Sized P B) : K ^ 3 * betaC K g F.toP c ≤ K ^ 3 + K * N.U + g * P := by
  have h1 := Colouring.beta_le K g (Uc g F.toP c) (Pc g F.toP c)
  rw [Uc_eq F.toP hN] at h1
  have h2 : g * Pc g F.toP c ≤ g * P := Nat.mul_le_mul_left _ (Pc_le F.toP hN hS)
  rw [betaC, Uc_eq F.toP hN]
  omega
end PaddedDescent.F.RebalF
