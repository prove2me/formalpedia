-- Prove2me | solution 1 for ClauseBound.ParityChecks.Count.Lof_pad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:09:11.610705+00:00
-- url     : https://prove2.me/submissions/9eab7211-3b10-4e3b-b2df-50623301fa1c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_a9.Def_ClauseBound_ParityChecks_ProgDefs
import Definitions.hex_b0.hex_4a.Def_ClauseBound_ParityChecks_Run
import Definitions.hex_f4.hex_be.Def_ClauseBound_ParityChecks_RunF
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Theorems.hex_1b.hex_1d.Thm_ClauseBound_ParityChecks_Count_getD_pad
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.Count
open Finset Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Eval ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.EvalW _root_.ParityChecks
namespace ClauseBound.ParityChecks.Count
theorem _root_.solution (ψ : Fml) (Lam : List Chk) (t : ℕ) : Lof ψ (Lam ++ List.replicate t []) = lam ψ.length Lam := by
  funext j
  unfold Lof lam
  rw [getD_pad]
end ClauseBound.ParityChecks.Count
