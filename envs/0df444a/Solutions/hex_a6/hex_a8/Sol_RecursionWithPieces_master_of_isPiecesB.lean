-- Prove2me | solution 1 for RecursionWithPieces.master_of_isPiecesB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:22:46.632229+00:00
-- url     : https://prove2.me/submissions/c5878370-040c-4d36-891e-4a7d892695c7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_52.hex_15.Def_RecursionWithPieces_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_34.hex_8c.Def_UniformInK_Top_FallBack
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_0a.hex_cb.Def_RecursionWithPieces_Master
import Theorems.hex_a4.hex_90.Thm_RecursionWithPieces_master_of_isPieces
import Theorems.hex_8f.hex_c8.Thm_GeneralPieces_Asymptotic_alpha_half
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open RecursionWithPieces
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks ClauseBound.Both UniformInK VariableBound GeneralPieces
namespace RecursionWithPieces
theorem _root_.solution {R : ∀ (Idx : Type) [Enc Idx], Solver Idx → (U → U × Idx) → (U → U) → (ℕ → ℝ) → (ℕ → ℝ) → Prop} (hEnd : StEndS R) {c : ℕ} {P₀ : PiecesF}
    {A : (lam : ℕ) → ℕ → Pieces.Four lam} {val : AppRunningTime.ValQ → ℤ} (h : Tied.IsPiecesB c P₀ A val) :
    R _ (solverAB P₀ val c) (pickAB P₀ val c) prec (SatK.rN 1 (1 / 2)) (SatM.rPow (1 / 2)) := by
  have h1 := master_of_isPieces hEnd h.1
  rw [AppRunningTime.alpha', Asymptotic.alpha_half] at h1
  exact h1
end RecursionWithPieces
