-- Prove2me | solution 2 for PI.LocCntLat.GC.dwMk_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:51:25.964771+00:00
-- url     : https://prove2.me/submissions/1a8866c3-d3d1-430c-abe6-18fed3c0a675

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
theorem solution (H : HermSp M V) {r : ℕ} (t : Term V M r) (N : Submodule M.L.O V) (a b : ↥(ThSharp H t N)) :
    dwMk H t N (a + b) = dwMk H t N a + dwMk H t N b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
