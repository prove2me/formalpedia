-- Prove2me | solution 1 for Printed.levelLoop_poly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:07:33.313229+00:00
-- url     : https://prove2.me/submissions/b612a1b1-6d43-48b9-b935-e55bf70b0820

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_25.hex_85.Def_Printed_HandOver
import Definitions.hex_d8.hex_64.Def_Eight_ViaGrouping_LevelEnd
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Mathlib.Tactic
import Definitions.hex_7e.hex_36.Def_Printed_LevelPoly
import Theorems.hex_eb.hex_19.Thm_Printed_lamOf_unary
import Theorems.hex_e6.hex_8f.Thm_Printed_networkOn_gridProcs_poly
import Theorems.hex_16.hex_67.Thm_Eight_Level_Cert_numPat8_polyT
import Theorems.hex_a1.hex_a8.Thm_Eight_Level_Cert_useRowP_polyT
import Theorems.hex_e5.hex_3d.Thm_Eight_stKeeps
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines QueryMachines.QueryMachine
namespace Printed
theorem _root_.solution (g : ℕ) (NM : NetMachine) (hN : NM.PolyTimeSteps) :
    (QueryMachine.sumRange (numPat8 g fun c : List Unit × List Unit => c.1.length)
      (QueryMachine.ite (useRowP g fun c : List Unit × List Unit => c.1.length) (networkOn g NM (gridProcs g false)) (networkOn g NM (gridProcs g true)))).PolyTimeSteps := by
  have hl := lamOf_unary
  obtain ⟨i1⟩ := networkOn_gridProcs_poly g false NM hN
  obtain ⟨i2⟩ := networkOn_gridProcs_poly g true NM hN
  have i3 := IsPolyQ.ite (Eight.Level.Cert.useRowP_polyT (lam := fun c : List Unit × List Unit => c.1.length) Eight.stKeeps g hl) (networkOn g NM (gridProcs g false)) (networkOn g NM (gridProcs g true))
  exact ⟨IsPolyQ.sumRange _ (Eight.Level.Cert.numPat8_polyT (lam := fun c : List Unit × List Unit => c.1.length) g hl)⟩
end Printed
