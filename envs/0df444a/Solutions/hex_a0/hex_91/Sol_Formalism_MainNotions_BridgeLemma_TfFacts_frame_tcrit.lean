-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.frame_tcrit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:56.711142+00:00
-- url     : https://prove2.me/submissions/e0bdfc16-35b9-4182-bead-8d56197ce9ae

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_8b.hex_65.Thm_Formalism_MainNotions_BridgeLemma_tf_ka
import Theorems.hex_3d.hex_63.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_gg_ge
import Theorems.hex_c7.hex_9f.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_tcrit_ge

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
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) {C3 : ℝ} (hCl : 4 ≤ Cl) (hC3 : 2 * C3 ≤ D.R.m)
    (hCu : Cu * large₂.sc.L ≤ (D.R.m : ℝ) - 1) (hD : cTvD D C3) (w : D.what₂.Word) (τ : D.what₂.Tau) :
    gg D ^ 2 ≤ kaS D ^ (2 * D.R.rS) * Tcrit D w τ := by
  have h := F.tcrit_ge hCl hC3 hCu hD w τ
  obtain ⟨hka0, hka1⟩ := tf_ka D F.hv
  have hg0 : 0 < gg D := lt_of_lt_of_le (by have := five_le_k_real D; positivity) F.gg_ge
  have hK1 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ (3 * D.R.rS) := one_le_pow₀ (by linarith [five_le_k_real D])
  have hpi : D.host.ka ≤ Real.pi ^ (2 * D.R.rS + 1) := by
    refine le_trans hka1 ?_
    calc Real.pi = Real.pi ^ 1 := (pow_one _).symm
      _ ≤ Real.pi ^ (2 * D.R.rS + 1) := pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega)
  have hs0 : 0 < kaS D ^ (2 * D.R.rS) := by unfold kaS; positivity
  have hx : D.host.ka ≤ Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) := by
    have : 0 < Real.pi ^ (2 * D.R.rS + 1) := by positivity
    nlinarith
  calc gg D ^ 2 = kaS D ^ (2 * D.R.rS) * (gg D ^ (2 * D.R.rS + 2) * (D.host.ka ^ (2 * D.R.rS + 1))⁻¹ * D.host.ka) := by
        unfold kaS; rw [div_pow]; field_simp; ring
    _ ≤ kaS D ^ (2 * D.R.rS) * (gg D ^ (2 * D.R.rS + 2) * (D.host.ka ^ (2 * D.R.rS + 1))⁻¹ *
          (Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS))) := by gcongr
    _ ≤ kaS D ^ (2 * D.R.rS) * Tcrit D w τ := by gcongr
end TfFacts
end Formalism.MainNotions.BridgeLemma
