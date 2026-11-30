-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.ColumnFamilies.qhM_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:36:52.293603+00:00
-- url     : https://prove2.me/submissions/3f15ad3d-9130-4573-a4a0-cc7fc6311c6f

import Definitions.hex_8e.hex_75.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QhMemDualWeyl
import Definitions.hex_69.hex_02.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QhEquivOfCount
import Definitions.hex_d4.hex_4e.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QhCountAll
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ} {R : Type} [CommRing R]
namespace Formalism.InvariantFactorPaths.ColumnFamilies
theorem _root_.solution (J : ℕ → Fin n) : qhM R 0 J = 1 := by
  unfold qhM qhN
  rw [dif_pos (Nat.zero_le n)]
  simp [Matrix.det_isEmpty]
end Formalism.InvariantFactorPaths.ColumnFamilies
