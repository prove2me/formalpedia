-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.Gam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:11:39.462076+00:00
-- url     : https://prove2.me/submissions/fecb9442-566f-477c-998b-914fc91f979d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_6f.hex_16.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_log
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) (u : D.what₂.Word) :
    (D.mem u).A.GamP ^ 2 ≤ Real.exp ((D.R.k : ℝ) / 4) := by
  have hG : 0 < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have e : (D.mem u).A.GamP = Real.exp (large₂.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) := by
    rw [← large₂.Gam_eq u, Real.exp_log hG]
  rw [e, sq, ← Real.exp_add, Real.exp_le_exp]
  have hx : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by
    have := one_le_scale_log large₂
    positivity
  have h1 := F.hGam
  have h2 := F.hk
  nlinarith
end TfFacts
end Formalism.MainNotions.BridgeLemma
