-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.isDegreeOff_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:31.014265+00:00
-- url     : https://prove2.me/submissions/1c642784-d27c-42ca-8522-1fd18b281ffb

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Theorems.hex_8c.hex_99.Thm_ReciprocityTheory_AnForm_M_isAnalyticSubset_empty
import Theorems.hex_ba.hex_2f.Thm_ReciprocityTheory_AnForm_M_det_fderiv_transition_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open FinHolAtlas
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.M
theorem _root_.solution (A : FinHolAtlas e X) : IsDegreeOff A A id 1 ∅ := by
  refine ⟨isAnalyticSubset_empty A, interior_empty, ?_, ?_, ?_, ?_⟩
  · rw [Set.preimage_id]
    exact isAnalyticSubset_empty A
  · rw [Set.preimage_id]
    exact interior_empty
  · intro x _
    rw [Set.preimage_id]
    exact Set.ncard_singleton x
  · intro j k y hy _ hk
    rw [Function.id_comp]
    exact det_fderiv_transition_ne_zero A j k hy hk
end ReciprocityTheory.AnForm.M
