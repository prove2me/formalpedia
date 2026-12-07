-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.ColumnFamilies.qb_evL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:03.37026+00:00
-- url     : https://prove2.me/submissions/64ae9056-0508-4934-968b-e4a08d37f409

import Definitions.hex_90.hex_1a.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_BCoreT
import Definitions.hex_0e.hex_ee.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementA
import Definitions.hex_89.hex_be.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QbIndepField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ}
theorem solution (M : GLMod n) (F : Type) [CommRing F] (nu : Fin n → ℤ) (x : M.ι → F) :
    qb_evL M F nu x = qb_ev M F nu x := by 
  rfl
