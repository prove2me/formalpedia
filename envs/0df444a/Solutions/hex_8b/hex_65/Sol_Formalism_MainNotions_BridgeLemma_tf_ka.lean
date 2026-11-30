-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tf_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:39.487294+00:00
-- url     : https://prove2.me/submissions/fa9bb5f9-63e3-4552-bf19-64c6c01c830f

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
theorem _root_.solution (D : D7) (hv : 1 ≤ D.host.v) : 0 < D.host.ka ∧ D.host.ka ≤ Real.pi := by
  unfold Host.ka
  exact ⟨div_pos Real.pi_pos (by linarith), div_le_self Real.pi_pos.le hv⟩
end Formalism.MainNotions.BridgeLemma
