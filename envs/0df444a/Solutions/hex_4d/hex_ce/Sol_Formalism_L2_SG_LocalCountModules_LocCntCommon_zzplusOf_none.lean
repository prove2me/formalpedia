-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.zzplusOf_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:57:15.721073+00:00
-- url     : https://prove2.me/submissions/790eb758-39ba-4a2f-b802-e4a58a736f38

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common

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
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (hs : M.split = none) {r : ℕ} (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (T T' : F) : HermSp.ZZplusOf M Zh T T' = Zh := by
  unfold HermSp.ZZplusOf
  rw [hs]
end Formalism.L2.SG.LocalCountModules.LocCntCommon
