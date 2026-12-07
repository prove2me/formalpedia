-- Prove2me | solution 2 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.tK_cjK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:43:11.836225+00:00
-- url     : https://prove2.me/submissions/677ca622-3f7c-49a3-a5f0-88717be76243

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
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
theorem solution (a : D.host.K) : tK D lam (cjK D a) = tKc D lam a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
