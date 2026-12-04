-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.pz_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:31:41.194374+00:00
-- url     : https://prove2.me/submissions/31b1b197-5cde-4e75-837c-ed796c3bd292

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove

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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (e : ℤ) : (0 : ℝ) < (p : ℝ) ^ e := zpow_pos (by exact_mod_cast hp.out.pos) e
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
