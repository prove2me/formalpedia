-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.mem_supSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:57.395869+00:00
-- url     : https://prove2.me/submissions/4ff2539b-7b9b-4dad-b194-f4b07d0c8a05

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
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
theorem solution {a : ℕ} {v : Vk k r} :
    v ∈ supSub k r a ↔ ∀ i : Fin (2 * r + k + 1), a ≤ i.val → v i = 0 := by 
  exact Iff.rfl
