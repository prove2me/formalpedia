-- Prove2me | solution 1 for Formalism.L2.G.posG_vOfH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:19.045146+00:00
-- url     : https://prove2.me/submissions/a34d3378-8c3e-48e0-95cf-0aa9a2fefff6

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_eb.hex_37.Thm_Formalism_L2_G_tau_add_nsmul
import Theorems.hex_f6.hex_75.Thm_Formalism_L2_G_orbRep_vOfH
import Theorems.hex_03.hex_b8.Thm_Formalism_L2_G_posG_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) (s : Fin (orderOf (zH φ h))) :
    posG (zH φ h) ⟨vOfH φ h t, s⟩ = tau1P φ (bsH φ h t + s.val • h) := by
  rw [posG_apply, orbRep_vOfH, tau_add_nsmul]
end Formalism.L2.G
