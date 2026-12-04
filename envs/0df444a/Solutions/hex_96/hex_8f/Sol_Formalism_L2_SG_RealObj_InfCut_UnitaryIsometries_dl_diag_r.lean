-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.dl_diag_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:41:27.957179+00:00
-- url     : https://prove2.me/submissions/62c94553-cc21-4cb2-9d14-90d55353f921

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (c : Fin (r + 1) → ℂ) :
    Dl (Matrix.diagonal c) r = ∏ i : Fin r, c (Fin.castSucc i) := by
  unfold Dl
  rw [dif_pos (Nat.le_succ r), Matrix.submatrix_diagonal _ _ (Fin.castLE_injective _), Matrix.det_diagonal]
  rfl
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
