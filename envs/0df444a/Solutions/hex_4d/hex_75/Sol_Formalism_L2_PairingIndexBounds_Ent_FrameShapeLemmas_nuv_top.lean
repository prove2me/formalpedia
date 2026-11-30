-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas.nuv_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:19.143828+00:00
-- url     : https://prove2.me/submissions/8a6fecf5-24d1-43b0-a527-e977a65f7378

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Theorems.hex_12.hex_7d.Thm_Formalism_L2_G_Pend_nuv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : X.nuv v (j + 1) s (NN X.G.P.m X.t (j + 1)) = 0 := by
  apply nuv_zero X v j s
  unfold NN
  have : j * (X.t + 1) < (j + 1) * (X.t + 1) := by nlinarith
  omega
end Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
