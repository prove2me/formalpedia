-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.HI.toExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:05.983885+00:00
-- url     : https://prove2.me/submissions/a899a80b-0a30-43a4-ab1a-4c113d2a232a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Theorems.hex_5e.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_HI_iff
import Theorems.hex_0b.hex_a9.Thm_Formalism_MainNotions_ColumnSystems_WindowHypotheses_cleaning_budget_nonneg
import Theorems.hex_58.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_HIext_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
namespace HI
theorem _root_.solution {C0 CYb Cde Ck CD Cb : ℝ} {X : Loc} (h : HI C0 CYb Cde Ck CD Cb X) :
    HIext C0 CYb Cde Ck CD Cb X := by
  obtain ⟨h0, hw⟩ := HI_iff.mp h
  have hJ := h0.cleaning_budget_nonneg
  exact HIext.of_le h0 (by linarith) (by linarith) hw
end HI
end Formalism.MainNotions.ColumnSystems
