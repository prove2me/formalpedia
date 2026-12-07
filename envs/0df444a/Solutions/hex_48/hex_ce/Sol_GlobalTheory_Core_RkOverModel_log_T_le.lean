-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.log_T_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:42:33.321528+00:00
-- url     : https://prove2.me/submissions/257a1f54-c45b-4e4a-80db-a817657bc243

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a8.hex_6d.Thm_GlobalTheory_Core_Rk_T_lt_cap
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_Core_Rk_Xu_pos
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_Core_Rk_f_mul_k_pos
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (D : D7) (u : D.what₂.Word) : Real.log ((D.mem u).A.T : ℝ) ≤ Real.log (D.mem u).A.Xu + 1 := by
  have hT : (0 : ℝ) < (D.mem u).A.T := by exact_mod_cast (D.mem u).A.T_prime.pos
  have hf := f_mul_k_pos D.R
  have h1 := Real.log_le_log hT (T_lt_cap D u).le
  rw [Real.log_mul (by positivity) (Xu_pos D u).ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((D.R.f : ℝ) * D.R.k))
  have h3 : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.k := by
    have := D.R.m_add_three_le_k
    have a : 0 < D.R.f * D.R.k := Nat.mul_pos (Nat.mul_pos two_pos D.R.ord_pos) (by omega)
    exact_mod_cast a
  have h4 : 1 / ((D.R.f : ℝ) * D.R.k) ≤ 1 := (div_le_one hf).2 h3
  linarith
end GlobalTheory.Core.RkOverModel
