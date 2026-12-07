-- Prove2me | solution 2 for PI.LocCntLat.GC.ddMk_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:43.425483+00:00
-- url     : https://prove2.me/submissions/ccb11814-5cee-4689-9355-644848193c91

import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Definitions.hex_58.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
theorem solution (H : HermSp M V) {r : ℕ} (t : Term V M r) (c : M.L.O) (a : ↥(MMsharp H t)) :
    ddMk H t (c • a) = c • ddMk H t a := by 
  first | rfl | exact map_smul _ _ _ | (ext; rfl) | (ext _ _; rfl)
