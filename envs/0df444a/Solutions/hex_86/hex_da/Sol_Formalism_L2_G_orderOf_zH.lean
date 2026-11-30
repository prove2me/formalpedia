-- Prove2me | solution 1 for Formalism.L2.G.orderOf_zH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:06:28.597931+00:00
-- url     : https://prove2.me/submissions/a922ef22-8e1d-4555-b7ba-617f1e2de46a

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_11.hex_16.Thm_Formalism_L2_G_orderOf_zPsi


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
theorem _root_.solution (φ : Formalism.HC.Frame) (h : φ.A) : orderOf (zH φ h) = addOrderOf h := by
  show orderOf (zPsi φ (φ.iota h)) = addOrderOf h
  rw [orderOf_zPsi]
  exact orderOf_ofAdd_eq_addOrderOf h
end Formalism.L2.G
