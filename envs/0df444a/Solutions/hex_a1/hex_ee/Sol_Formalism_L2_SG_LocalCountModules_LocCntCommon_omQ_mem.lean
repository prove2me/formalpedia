-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.omQ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:47:39.304938+00:00
-- url     : https://prove2.me/submissions/c9a98e7b-05a7-426b-ae40-4e0710b5d1f4

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Theorems.hex_af.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_perpX_iff
import Theorems.hex_17.hex_c1.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (f f' : Fin (r + 1) → V) (hD : IsUnit (H.Dl f f' (r + 1))) :
    omQ H f f' ∈ H.perp (H.X f') := by
  rw [mem_perpX_iff]
  intro a
  rw [h_omQ_f' H f f' hD, if_neg (Fin.castSucc_lt_last a).ne]
end Formalism.L2.SG.LocalCountModules.LocCntCommon
