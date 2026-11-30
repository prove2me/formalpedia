-- Prove2me | solution 1 for Formalism.L2.Theta.tauE_sqrtMinusD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:01.700748+00:00
-- url     : https://prove2.me/submissions/3f14a735-f76f-48ca-90d9-ebd521a45b2e

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Theorems.hex_ae.hex_da.Thm_Formalism_L2_Theta_sigmaOf_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism Formalism.L2 Formalism.L2.Theta
namespace Formalism.L2.Theta
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) :
    tauE D τ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := by
  have h1 := sigmaOf_sqrtMinusD D (D.eTau τ).1 (D.eTau τ).2
  show D.host.φ₀ ((D.host.sigmaOf (D.eTau τ).1) D.host.sqrtMinusD) = _
  rw [h1]
  exact D.host.φ₀_mem
end Formalism.L2.Theta
