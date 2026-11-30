-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.secondProj_conj_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:39.517228+00:00
-- url     : https://prove2.me/submissions/9a603f29-04d7-4b26-a33a-b0aa2e716e5d

import Definitions.hex_22.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondIsoComponentLinearOf
import Definitions.hex_2a.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_AdeleInfiniteComponentApply
import Theorems.hex_cb.hex_fc.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_adeleInfiniteComponent_apply
import Theorems.hex_c4.hex_bd.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_adele_ext_components
import Theorems.hex_5f.hex_8c.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_cjR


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g)
include hs
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
theorem _root_.solution (x : E) : p2 g ((M.L.cj : E →+* E) x) = p1 g x := by
  rw [adeleInfiniteComponent_apply, adele_ext_components, e_cjR]
end Formalism.L2.SG.LocalCountModules.AlgGSplit
