-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.idem_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:32.671536+00:00
-- url     : https://prove2.me/submissions/21e7b957-82c6-4663-bd7a-2ec07eda7c91

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_fd.hex_f1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_lamC_phi_zero_eq
import Theorems.hex_e4.hex_55.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_eq_one_of_close
import Theorems.hex_f2.hex_90.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_pzpow_lt_one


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
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {ε : 𝓞 D.host.K} (hId : IsIdem D lam m ε) :
    ‖tK D lam (ε : D.host.K) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ‖tK D lam (ε : D.host.K)‖ = 1 ∧
      ‖tKc D lam (ε : D.host.K)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨h1, h2⟩ := hId
  rw [lamC_phi_zero_eq] at h1 h2
  exact ⟨h1, norm_eq_one_of_close (lt_of_le_of_lt h1 (pzpow_lt_one hm)), h2⟩
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
