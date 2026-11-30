-- Prove2me | solution 1 for GlobalTheory.T.segment_linked_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:06:09.443198+00:00
-- url     : https://prove2.me/submissions/185a6860-8e86-4afd-bdf4-267d9ac03125

import Mathlib
import Definitions.hex_b8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShift
import Mathlib
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShiftStatement
import Theorems.hex_cd.hex_85.Thm_GlobalTheory_SmGL_Segment_linked_nu_nu_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Δ : Segment k) (t : ℝ), (Δ.nu (t : ℂ)).Linked (Δ.nu ((t - 1 : ℝ) : ℂ)) := by
  first | exact @GlobalTheory.SmGL.Segment.linked_nu_nu_sub_one | exact GlobalTheory.SmGL.Segment.linked_nu_nu_sub_one | (intros; apply GlobalTheory.SmGL.Segment.linked_nu_nu_sub_one <;> assumption)
end _root_.GlobalTheory.T
