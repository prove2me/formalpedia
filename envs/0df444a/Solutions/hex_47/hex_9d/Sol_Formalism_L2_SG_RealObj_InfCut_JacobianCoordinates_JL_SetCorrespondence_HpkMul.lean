-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.HpkMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:14:17.73031+00:00
-- url     : https://prove2.me/submissions/2da4c4a9-9874-4574-bdc7-d38e03d0ca26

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
theorem _root_.solution (A : Mk k r) (p : Fin (2 * r + k + 1)) (hp : p.val < r) (j : Fin (2 * r + k + 1)) :
    (Formalism.QuantumDeterminants.Hpk k r * A) p j = A ⟨2 * r + k - p.val, by omega⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * r + k - p.val, by omega⟩]
  · rw [Hpk_apply', if_pos ⟨hp, by show p.val + (2 * r + k - p.val) = 2 * r + k; omega⟩, one_mul]
  · intro q _ hq
    have : q.val ≠ 2 * r + k - p.val := fun h => hq (Fin.ext h)
    rw [Hpk_apply', if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
