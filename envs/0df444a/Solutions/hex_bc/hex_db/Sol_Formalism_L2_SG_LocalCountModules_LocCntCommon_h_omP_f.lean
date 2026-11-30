-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.h_omP_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:40.891153+00:00
-- url     : https://prove2.me/submissions/55d6fd57-4cc8-4701-88cc-d957c5cfa160

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Theorems.hex_27.hex_42.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3
import Theorems.hex_a6.hex_16.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_full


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
theorem _root_.solution (f f' : Fin (r + 1) → V) (hD : IsUnit (H.Dl f f' (r + 1))) (a : Fin (r + 1)) :
    H.h (omP H f f') (f a) = if a = Fin.last r then 1 else 0 := by
  rw [omP, H.h_smul_left, h_om'_f, ← dl_full]
  split_ifs
  · exact Ring.inverse_mul_cancel _ hD
  · exact mul_zero _
end Formalism.L2.SG.LocalCountModules.LocCntCommon
