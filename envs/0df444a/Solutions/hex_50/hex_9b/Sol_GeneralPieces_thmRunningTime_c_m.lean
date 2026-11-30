-- Prove2me | solution 1 for GeneralPieces.thmRunningTime_c_m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:10:16.580063+00:00
-- url     : https://prove2.me/submissions/dfa4ac2d-3ba0-4ad7-ab4f-64e867b1a622

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_50.hex_87.Def_GeneralPieces_Top_EndM
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_b8.hex_02.Def_ClauseBound_ParityChecks_EndOL
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_46.hex_fa.Def_ClauseBound_ParityChecks_BudgetOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_7c.hex_98.Def_ClauseBound_ParityChecks_Ev
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Definitions.hex_15.hex_08.Def_ClauseBound_ParityChecks_Shape
import Definitions.hex_49.hex_32.Def_ClauseBound_ParityChecks_Bridge
import Definitions.hex_32.hex_5e.Def_ClauseBound_ParityChecks_ChoiceByPotential
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_9a.hex_3e.Def_ClauseBound_TopN_Walk
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_a8.hex_ab.Def_CountKSatRate_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Theorems.hex_ff.hex_ff.Thm_P2M_GeneralPieces_x_Of_ge_2a558e3f9765
import Theorems.hex_78.hex_ea.Thm_P2M_GeneralPieces_x_Of_pow_e8c07e605600
import Theorems.hex_cd.hex_47.Thm_GeneralPieces_partC_m_tied
import Theorems.hex_e5.hex_28.Thm_GeneralPieces_Top_countInRate_of_topM
import Theorems.hex_d6.hex_9b.Thm_GeneralPieces_mayAssume
import Theorems.hex_e3.hex_67.Thm_GeneralPieces_to_par_one
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_2c.hex_fd.Thm_PaddedDescent_F_Price_rho_lt
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen
namespace GeneralPieces
theorem _root_.solution (ρ : ℝ) (c : ℕ) (hE : AppRunningTime.Exist ρ c) : SatM.CountInRate (SatM.rPow (AppRunningTime.alpha' ρ)) := by
  obtain ⟨P, A', val, h⟩ := hE
  obtain ⟨P', h', -, hcap⟩ := mayAssume ρ c P A' val h
  obtain ⟨hP, hKeeps, hm⟩ := to_par_one h' fun tr lam i _ _ => hcap tr lam i
  exact Top.countInRate_of_topM (partC_m_tied h.rho_ge h.rho_lt hP hm hKeeps (x₀Of_ge c) (x₀Of_pow c))
end GeneralPieces
