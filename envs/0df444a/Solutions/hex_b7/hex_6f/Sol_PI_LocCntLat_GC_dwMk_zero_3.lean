-- Prove2me | solution 3 for PI.LocCntLat.GC.dwMk_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:49:33.634484+00:00
-- url     : https://prove2.me/submissions/68ea1360-d80f-4336-bfcf-8446b92f10fc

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
theorem solution (H : HermSp M V) {r : ℕ} (t : Term V M r) (N : Submodule M.L.O V) :
    dwMk H t N 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dwMk; first | rfl | simp_all | ring | omega | grind | aesop)
