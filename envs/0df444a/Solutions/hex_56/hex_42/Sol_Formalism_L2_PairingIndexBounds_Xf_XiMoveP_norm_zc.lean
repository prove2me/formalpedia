-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:38.710563+00:00
-- url     : https://prove2.me/submissions/768a0b4c-b5df-4853-a6c8-42b1e220bb3e

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (a : ℤ_[p]) : ‖zc a‖ = ‖a‖ := by
  unfold zc
  rw [show (algebraMap ℚ_[p] ℂ_[p]) (a : ℚ_[p]) = ((a : ℚ_[p]) : ℂ_[p]) from rfl, PadicComplex.norm_extends']
  rfl
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
