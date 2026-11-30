-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.gdet_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:58.426504+00:00
-- url     : https://prove2.me/submissions/f9a60ff4-7d88-4287-98e0-f452eb525e36

import Definitions.hex_3e.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CoordGHolds
import Definitions.hex_e1.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_CoordU
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Definitions.hex_77.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_CoordGU
import Theorems.hex_22.hex_2f.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_gdet_eq
import Theorems.hex_29.hex_1a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_swap_r


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) : H.Gdet f' f T' T = H.Gdet f f' T T' := by
  rw [gdet_eq, gdet_eq, dl_swap_full, dl_swap_r, M.L.cj_cj, M.L.cj_cj, mul_comm T' T]
  ring
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
