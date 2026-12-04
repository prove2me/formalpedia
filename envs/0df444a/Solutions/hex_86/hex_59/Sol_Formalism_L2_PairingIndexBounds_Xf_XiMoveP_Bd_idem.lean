-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:04.640226+00:00
-- url     : https://prove2.me/submissions/7ee3f70a-1b1d-431c-bf18-d6e900d852e4

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_5a.hex_14.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_norm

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
namespace Bd
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {ε : 𝓞 D.host.K} (hId : IsIdem D lam m ε) :
    Bd D lam (ε : D.host.K) 0 (-(m : ℤ)) := by
  obtain ⟨-, h1, h2⟩ := idem_norm D lam hm hId
  exact ⟨by rw [h1, zpow_zero], h2⟩
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
