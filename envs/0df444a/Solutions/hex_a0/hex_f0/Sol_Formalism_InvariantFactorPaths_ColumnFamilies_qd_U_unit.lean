-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.ColumnFamilies.qd_U_unit
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:50:50.082703+00:00
-- url     : https://prove2.me/submissions/510de0eb-75b8-4f37-9b73-52bd2ee093c0

import Definitions.hex_78.hex_ca.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_FiltrationTheoremOfClauses
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_d0.hex_1c.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_EqSmulCanonicalOfUnipotentInvariant
import Theorems.hex_cc.hex_57.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qd_evGLR_mapCoord
import Theorems.hex_bf.hex_0c.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qd_evGL_detU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
open Formalism.GradedWeylDivisibility
variable {n : ℕ}
variable [NeZero n]
namespace Formalism.InvariantFactorPaths.ColumnFamilies
theorem _root_.solution {R' : Type} [CommRing R'] [Algebra ℚ R'] (x : GL (Fin n) R') (mu : Fin n → ℤ) :
    IsUnit (evGLR (R := ℚ) x (qd_U mu)) := by
  unfold qd_U
  rw [qd_evGLR_mapCoord, qd_evGL_detU]
  exact Units.isUnit _
end Formalism.InvariantFactorPaths.ColumnFamilies
