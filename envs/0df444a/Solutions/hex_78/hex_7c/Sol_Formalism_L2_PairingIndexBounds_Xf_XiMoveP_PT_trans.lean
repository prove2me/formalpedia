-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:31.944552+00:00
-- url     : https://prove2.me/submissions/d979ed29-709b-4acf-9451-63aac0cf58c6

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace PT
theorem _root_.solution {p : ℕ} {S S' : AddSubgroup V} {Np : ℕ} (h : ∀ v ∈ S, ((p : ℂ) ^ Np) • v ∈ S') {x : V}
    (hx : PT p S x) : PT p S' x := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨Np + a, by rw [pow_add, mul_smul]; exact h _ ha⟩
end PT
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
