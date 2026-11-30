-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AddBlockDimension_plusMap_X_new_a2cdbbbaf1b3
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T00:44:50.079568+00:00
-- url     : https://prove2.me/submissions/0029ddfa-2687-4a58-b376-0ecffdbb1f51

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_af.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicNew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.AddBlockDimension
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
  (D : AddBlockData P)
namespace GroundTheory.Heights₂.Heights.AddBlockDimension
theorem _root_.solution (j : Fin (D.size + 1)) :
    plusMap D (X (D.newCoord j)) = C (D.elt j) * X none := by
  simp [plusMap, AddBlockData.extMap, AddBlockData.newCoord, AddBlockData.extVal]
end GroundTheory.Heights₂.Heights.AddBlockDimension
