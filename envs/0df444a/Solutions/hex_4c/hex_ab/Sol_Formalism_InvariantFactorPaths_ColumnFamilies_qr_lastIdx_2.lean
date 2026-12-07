-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.ColumnFamilies.qr_lastIdx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:16.010616+00:00
-- url     : https://prove2.me/submissions/24b22992-eada-4c19-9112-c37053cf3428

import Definitions.hex_32.hex_cc.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightSpaceFinite
import Definitions.hex_28.hex_5c.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightIntegral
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
theorem solution (m : ℕ) : lastIdx (m + 1) = Fin.last m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
