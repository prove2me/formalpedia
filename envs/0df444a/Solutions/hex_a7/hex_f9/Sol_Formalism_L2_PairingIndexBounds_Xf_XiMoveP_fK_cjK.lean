-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.fK_cjK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:42:13.502121+00:00
-- url     : https://prove2.me/submissions/b969e849-5236-4d17-99e5-aab83e371ce0

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (a : D.host.K) : fK D (cjK D a) = starRingEnd ℂ (fK D a) :=
  Formalism.BasicNotions.Examples₂.emb_conj _ _ _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
