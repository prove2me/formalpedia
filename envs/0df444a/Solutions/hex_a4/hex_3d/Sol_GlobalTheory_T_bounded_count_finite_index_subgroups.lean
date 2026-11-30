-- Prove2me | solution 1 for GlobalTheory.T.bounded_count_finite_index_subgroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:21:13.460425+00:00
-- url     : https://prove2.me/submissions/509ed41b-7a77-4aad-b200-2611cf17880a

import Mathlib
import Definitions.hex_3c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroups
import Mathlib
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Theorems.hex_d1.hex_a3.Thm_GlobalTheory_exists_card_subgroups_containing_nsmul_le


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
theorem _root_.solution : ∀ (A : Type) [AddCommGroup A] [Module.Finite ℤ A], ∃ c : ℕ, ∀ M : ℕ, 0 < M →
    ∃ T : Finset (AddSubgroup A), T.card ≤ M ^ c ∧ ∀ H : AddSubgroup A, (∀ x : A, M • x ∈ H) → H ∈ T := by
  first | exact @GlobalTheory.exists_card_subgroups_containing_nsmul_le | exact GlobalTheory.exists_card_subgroups_containing_nsmul_le | (intros; apply GlobalTheory.exists_card_subgroups_containing_nsmul_le <;> assumption)
end _root_.GlobalTheory.T
