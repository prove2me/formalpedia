-- Prove2me | solution 1 for GlobalTheory.IndEtaleUnion.isDirected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:25.883778+00:00
-- url     : https://prove2.me/submissions/6c56c6c6-01e8-4822-a882-ad4eceeebc1a

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
import Theorems.hex_69.hex_ec.Thm_GlobalTheory_IndEtaleUnion_exists_finset_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
variable {A S}
namespace GlobalTheory.IndEtaleUnion
theorem _root_.solution
    (h : ∀ s : Finset S, ∃ T : Subalgebra A S, Algebra.Etale A T ∧ (s : Set S) ⊆ T) :
    IsDirectedOrder (EtaleSub A S) := by
  classical
  refine ⟨fun T U => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_adjoin T
  obtain ⟨t, ht⟩ := exists_finset_adjoin U
  obtain ⟨V, hV, hst⟩ := h (s ∪ t)
  rw [Finset.coe_union, Set.union_subset_iff] at hst
  refine ⟨⟨V, hV⟩, ?_, ?_⟩
  · change T.1 ≤ V
    rw [← hs]
    exact Algebra.adjoin_le hst.1
  · change U.1 ≤ V
    rw [← ht]
    exact Algebra.adjoin_le hst.2
end GlobalTheory.IndEtaleUnion
