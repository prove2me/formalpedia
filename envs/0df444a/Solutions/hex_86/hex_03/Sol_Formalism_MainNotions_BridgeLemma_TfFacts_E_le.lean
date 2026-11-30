-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.E_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:53.053052+00:00
-- url     : https://prove2.me/submissions/18681444-c881-41b5-b21d-66a480e62e1e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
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
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) : (D.R.f : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - D.R.k) ≤ 8 := by
  have h1 : (D.R.f : ℝ) ≤ (2 : ℝ) ^ D.R.k := by
    have : D.R.f ≤ 2 ^ D.R.k := le_trans F.hfk (Nat.lt_two_pow_self).le
    exact_mod_cast this
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ D.R.k := by positivity
  have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h3, ← mul_div_assoc, div_le_iff₀ h2]
  nlinarith
end TfFacts
end Formalism.MainNotions.BridgeLemma
