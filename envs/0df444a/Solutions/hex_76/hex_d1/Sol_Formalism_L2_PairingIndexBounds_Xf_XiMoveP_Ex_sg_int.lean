-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ex_sg_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:51:31.801384+00:00
-- url     : https://prove2.me/submissions/721e171a-61b3-469d-bd23-39a3fca117eb

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_f8.hex_57.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ex_int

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
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (sg k : ℤ) : Ex ((sg : ℝ) * (k : ℝ)) = 1 := by
  have := Ex_int (sg * k)
  rwa [Int.cast_mul] at this
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
