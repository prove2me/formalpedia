-- Prove2me | solution 2 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.mbeShift_eCl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:10:39.537386+00:00
-- url     : https://prove2.me/submissions/91ebc418-69ee-47bb-97f1-cf4b46c81699

import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
import Definitions.hex_55.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DetUpdateRowLastSingle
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {R : Type} [CommRing R] {r : ℕ}
theorem solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (c : R) :
    mbeShift Z c (eCl (Z + cornerM r c)) = eCl Z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
