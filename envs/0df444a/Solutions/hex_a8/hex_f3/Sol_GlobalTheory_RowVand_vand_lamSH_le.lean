-- Prove2me | solution 1 for GlobalTheory.RowVand.vand_lamSH_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:01.544176+00:00
-- url     : https://prove2.me/submissions/e85d7c77-16cd-4dc0-bec7-994b4d0a7a9e

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
import Theorems.hex_35.hex_88.Thm_GlobalTheory_RowVand_vand_lam_le_cfg
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_04.hex_43.Thm_Formalism_MainNotions_BridgeLemma_Vand_lam
import Theorems.hex_5e.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_Vand_u
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_43.hex_43.Thm_Formalism_MainNotions_BridgeLemma_log_b
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_ae.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_lt_b
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset
namespace GlobalTheory.RowVand
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ),
    Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → 40 ≤ Cl → ∀ u τ,
      vand (lamSH D.R (D.hc τ)) ≤ Real.exp (10 * D.R.k * D.R.m * large₂.sc.L) * vand (uS D u τ) := by
  intro D large₂ C' Cl Cg cb Cu cT CT C0 hH h40 u τ
  obtain ⟨hS, hD, -⟩ := hH
  have hok := BridgeLemma.cfg_ok hD hS τ
  have hsm := BridgeLemma.cfg_small hS h40 τ
  unfold StandingNumericalData at hD
  obtain ⟨-, -, -, -, d5, -⟩ := hD
  rw [← BridgeLemma.Vand_lam D τ, ← BridgeLemma.Vand_u D u τ (d5 u τ)]
  have hb : large₂.sc.b ^ 2 = Real.exp (2 * large₂.sc.L) := by
    rw [← BridgeLemma.log_b large₂, two_mul, Real.exp_add, Real.exp_log (by linarith [BridgeLemma.one_lt_b large₂]), sq]
  have hmk : D.R.m ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  exact vand_lam_le_cfg (BridgeLemma.cfgOf D τ) hok hsm.hvth hmk large₂.sc.L (BridgeLemma.one_le_L large₂)
    (fun j h1 h2 => hb ▸ hsm.hbj j h1 h2) _ (BridgeLemma.isWord_deOf D u)
end GlobalTheory.RowVand
