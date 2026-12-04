-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.isGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:35.445193+00:00
-- url     : https://prove2.me/submissions/47271d31-c058-4b38-8685-54585cbe2b74

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_a0.hex_a9.Thm_Formalism_L2_SG_Pf_LocUnramB_int_mul
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul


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
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution {A A' : Matrix (Fin n) (Fin n) B} (h : IsGL R A) (h' : IsGL R A') : IsGL R (A * A') := by
  obtain ⟨hA, C, hC, hAC⟩ := h
  obtain ⟨hA', C', hC', hAC'⟩ := h'
  refine ⟨int_mul R hA hA', C' * C, int_mul R hC' hC, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A' C' C, hAC', Matrix.one_mul, hAC]
end Formalism.L2.SG.Pf.LocUnramB
