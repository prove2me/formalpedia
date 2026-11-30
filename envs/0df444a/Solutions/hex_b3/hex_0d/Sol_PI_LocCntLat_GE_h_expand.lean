-- Prove2me | solution 1 for PI.LocCntLat.GE.h_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:56.944963+00:00
-- url     : https://prove2.me/submissions/bd3501b8-adf6-467f-9d59-aac68d276f2b

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_1f.hex_22.Thm_P2M_PI_LocCntLat_GE_h_add_right__d979f1c6a622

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
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocCntLat.GE
theorem _root_.solution (H : HermSp M V) (x a y b : V) :
    H.h (x + a) (y + b) = H.h x y + H.h x b + H.h a y + H.h a b := by
  rw [H.h_add_left, h_add_right', h_add_right']
  abel
end PI.LocCntLat.GE
