-- Prove2me | solution 1 for Formalism.L2.G.vOfH_bsH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:37:05.392184+00:00
-- url     : https://prove2.me/submissions/6c5a5c74-12e6-48f3-8123-f2e196a1c116

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_fb.hex_c7.Thm_Formalism_L2_G_vOfH_add_nsmul
import Theorems.hex_7f.hex_8e.Thm_Formalism_L2_G_bsH_orb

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
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) : vOfH φ h (bsH φ h t) = vOfH φ h t := by
  obtain ⟨i, hi⟩ := bsH_orb φ h t
  rw [← vOfH_add_nsmul φ h (bsH φ h t) i, hi]
end Formalism.L2.G
