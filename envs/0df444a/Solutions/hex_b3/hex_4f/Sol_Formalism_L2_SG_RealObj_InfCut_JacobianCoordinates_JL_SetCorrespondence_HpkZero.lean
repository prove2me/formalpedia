-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.HpkZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:14:25.756972+00:00
-- url     : https://prove2.me/submissions/e7f7e7b1-278b-47e7-9e3e-1a6d8f0c9872

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Theorems.hex_d1.hex_78.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
theorem _root_.solution (p : Fin (2 * r + k + 1)) (hp : p.val < r) (j : Fin (2 * r + k + 1)) (hj : j.val ≤ r + k) :
    Formalism.QuantumDeterminants.Hpk k r p j = 0 := by
  rw [Hpk_apply', if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
