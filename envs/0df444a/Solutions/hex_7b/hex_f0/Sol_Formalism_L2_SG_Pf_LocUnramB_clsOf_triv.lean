-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.clsOf_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:05.192925+00:00
-- url     : https://prove2.me/submissions/40c545d9-223d-44d6-a9a8-a26a158fa354

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_57.hex_83.Thm_Formalism_L2_SG_Pf_LocUnramB_cok_sub_of_isGL
import Theorems.hex_90.hex_ad.Thm_Formalism_L2_SG_Pf_LocModel_sub_iff_triv
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution (M : Loc.Model F E) {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) E) (h : IsGL M.R A) :
    clsOf M A = some (LocModel.trivCls M m) := by
  obtain ⟨hA, C, hC, hAC⟩ := h
  have hu : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAC
  unfold clsOf
  rw [dif_pos ⟨hA, hu⟩]
  congr 1
  apply (LocModel.sub_iff_triv M _).1
  exact cok_sub_of_isGL M _ ⟨hA, C, hC, hAC⟩
end Formalism.L2.SG.Pf.LocUnramB
