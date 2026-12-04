-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.approxK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:40.853355+00:00
-- url     : https://prove2.me/submissions/de68652c-f810-4ef6-b3ea-a38e034dccc6

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_58.hex_03.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tKc_cjK
import Theorems.hex_39.hex_f7.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_approxKc
import Theorems.hex_92.hex_33.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ip_cjK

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
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {n : ℕ} {ε : 𝓞 D.host.K} (hId : IsIdem D lam (2 * n + 2) ε) (a : D.host.K)
    (ha : Ip D lam a) : ∃ m : Fin (p ^ n), ‖tK D lam a - ((m : ℕ) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨m, hm⟩ := approxKc D lam hId (cjK D a) (Ip_cjK D lam ha)
  exact ⟨m, by rwa [tKc_cjK] at hm⟩
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
