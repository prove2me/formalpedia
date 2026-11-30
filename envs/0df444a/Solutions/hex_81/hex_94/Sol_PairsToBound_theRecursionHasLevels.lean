-- Prove2me | solution 1 for PairsToBound.theRecursionHasLevels
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:57:37.670666+00:00
-- url     : https://prove2.me/submissions/6dc67f52-5b55-4fb8-975b-baa5cb397154

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_f8.hex_32.Def_GeneralPieces_Rec_Chain
import Definitions.hex_24.hex_92.Def_GeneralPieces_Rec_Rate
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Theorems.hex_bd.hex_59.Thm_PairsToBound_seq_of_rate
import Theorems.hex_9b.hex_c6.Thm_ClauseBound_Alg_Need_stNeedG
import Theorems.hex_3e.hex_d6.Thm_CountKSat_ProgC_pick_spec
import Theorems.hex_9b.hex_24.Thm_GeneralPieces_Chain_stChain2
import Theorems.hex_93.hex_b8.Thm_GeneralPieces_K_idx
import Theorems.hex_a1.hex_25.Thm_GeneralPieces_par_of_isPieces
import Theorems.hex_bc.hex_37.Thm_GeneralPieces_pick_spec
import Theorems.hex_5c.hex_37.Thm_GeneralPieces_solveG2
import Theorems.hex_91.hex_3a.Thm_GeneralPieces_solver_poly
import Theorems.hex_e1.hex_31.Thm_GeneralPieces_stRate2
import Theorems.hex_2c.hex_fd.Thm_PaddedDescent_F_Price_rho_lt


set_option autoImplicit false
section
section
open PairsToBound
open Turing Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.Seq Levels.Gen GeneralPieces MainTheoremForms
namespace PairsToBound
theorem _root_.solution : TheRecursionHasLevels := by
  intro c
  obtain ⟨C₀, hC⟩ := seq_of_rate Chain.stChain2 stRate2 solveG2 Need.stNeedG c
  refine ⟨C₀, fun ρ x₀ P A val h hx hx2 => ?_⟩
  obtain ⟨hP, hKeeps, hm⟩ := par_of_isPieces h
  obtain ⟨hp1, hp2, hp3, hp4⟩ := pick_spec (Tied.recOf P val c) x₀
  obtain ⟨Q, hQ, hpick⟩ := hC (Tied.recOf P val c) ρ x₀ h.rho_ge h.rho_lt hP hm hx hx2 _ hp1 hp2 hp3 hp4
  exact ⟨Q, solver_poly _ hKeeps, fun l => by rw [hQ, K_idx], hpick⟩
end PairsToBound
