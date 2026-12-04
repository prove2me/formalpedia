-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.frmMove_frmBack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:52.404654+00:00
-- url     : https://prove2.me/submissions/629b87ab-f781-4f15-809d-8d86da2489e9

import Definitions.hex_0e.hex_28.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmTwoPendantIff
import Definitions.hex_69.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_SubstInvFActS
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open scoped Kronecker Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution (X : Sys p) {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} {L0 : (X.Pj j).Tup}
    (γ : (X.Lv.lev j La.1).Γ) (h : La.2 = (X.Lv.lev j La.1).smul γ L0) (φ0 : Frm X j (La.1, L0) La') :
    frmMove X γ h (frmBack X γ h φ0) = φ0 := by
  cases φ0 with
  | mk g g' hg hg' =>
    unfold frmMove frmBack
    congr 1
    funext v
    exact inv_mul_cancel_left _ _
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
