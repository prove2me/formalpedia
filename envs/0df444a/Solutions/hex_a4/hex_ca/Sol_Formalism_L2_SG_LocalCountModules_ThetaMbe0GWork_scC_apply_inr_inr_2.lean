-- Prove2me | solution 2 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.scC_apply_inr_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:11.558597+00:00
-- url     : https://prove2.me/submissions/04c9d2c9-2c9e-4ff5-a324-7f94e556c5ee

import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
import Definitions.hex_8d.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaGC
import Definitions.hex_a5.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCApplyInlInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] (cj : E →+* E) (qi : E) {r : ℕ}
theorem solution (α β : E) (a b : Fin (r + 1)) :
    scC r α β (Sum.inr a) (Sum.inr b) = if a = b then (if a = Fin.last r then α else 1) else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
