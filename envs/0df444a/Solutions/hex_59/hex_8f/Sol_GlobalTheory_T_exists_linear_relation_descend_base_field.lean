-- Prove2me | solution 1 for GlobalTheory.T.exists_linear_relation_descend_base_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:29:01.877024+00:00
-- url     : https://prove2.me/submissions/66d90c2c-8730-44e3-ab0d-91f55a52e84b

import Mathlib
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearRelationDescendBaseField
import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearRelationDescendBaseFieldStatement
import Theorems.hex_8f.hex_a8.Thm_GlobalTheory_linRelation_descend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (ι : Type) [Fintype ι] (V : Set (ι → K)) (c : ι → Ω), c ≠ 0 → (∀ v ∈ V, ∑ s, c s * algebraMap K Ω (v s) = 0) → ∃ d : ι → K, d ≠ 0 ∧ ∀ v ∈ V, ∑ s, d s * v s = 0 := by
  first | exact @GlobalTheory.linRelation_descend | exact GlobalTheory.linRelation_descend | (intros; apply GlobalTheory.linRelation_descend <;> assumption)
end _root_.GlobalTheory.T
