-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:29:48.357584+00:00
-- url     : https://prove2.me/submissions/0a986112-d9f4-44e8-8cde-d9f59d8f7adf

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (p : ℕ) (f : HH D → ℝ) :
    ∑ t0 ∈ reps X p, ∑ s ∈ topsOn X p t0, f s = ∑ s ∈ D.host.TT, f s := by
  unfold topsOn reps
  rw [Finset.sum_fiberwise_of_maps_to]
  intro x _
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
end Formalism.MainNotions.AuxBlock8.Pf
