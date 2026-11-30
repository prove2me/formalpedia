-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.aEff_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:29.043954+00:00
-- url     : https://prove2.me/submissions/26216b61-b387-4603-9c94-3a7ef3e761ed

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_cc.hex_68.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_Del1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
namespace TfFacts
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) (hCl : 4 ≤ Cl) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    0 < aEff D u τ ∧ aEff D u τ ≤ bOne D τ 1 * large₂.sc.b ^ Cu := by
  have hK := five_le_k_real D
  have hDel := F.Del1
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hKD : 1 ≤ (D.R.k : ℝ) * D.s.Del := by nlinarith
  have hv1 : 0 ≤ vOne D τ 1 := F.dv τ 1 le_rfl (by have := D.R.m_add_three_le_k; omega)
  have hu := F.du u τ
  have hu1 : 1 ≤ uOne D u τ 1 := by nlinarith
  have hbC : 1 ≤ large₂.sc.b ^ Cu := le_trans hu1 (F.hu1 u τ)
  have hb := F.hb1 τ 1 le_rfl (by have := D.R.two_le_m; omega)
  have hb8 : 8 * ((D.R.k : ℝ) * D.s.Del) ≤ bOne D τ 1 := by
    refine le_trans ?_ hb
    have : (8 : ℝ) ≤ Cl * D.R.m := by nlinarith
    calc 8 * ((D.R.k : ℝ) * D.s.Del) ≤ (Cl * D.R.m) * ((D.R.k : ℝ) * D.s.Del) := by gcongr
      _ = Cl * ((D.R.m : ℝ) * D.R.k * D.s.Del) := by ring
  have hb0 : 0 < bOne D τ 1 := by linarith
  by_cases hT : IsTop D τ
  · rw [aEff, if_pos hT]
    obtain ⟨t1, t2⟩ := F.dt τ hT
    have hbp : 0 < bTop D τ := by linarith
    refine ⟨by positivity, ?_⟩
    refine le_trans (div_le_self (by positivity) hKD) ?_
    rw [mul_comm]
    exact mul_le_mul (by linarith) (F.hu1 u τ) (by linarith) hb0.le
  · rw [aEff, if_neg hT]
    refine ⟨by nlinarith, ?_⟩
    have := F.dn u τ hT
    nlinarith
end TfFacts
end Formalism.MainNotions.BridgeLemma
