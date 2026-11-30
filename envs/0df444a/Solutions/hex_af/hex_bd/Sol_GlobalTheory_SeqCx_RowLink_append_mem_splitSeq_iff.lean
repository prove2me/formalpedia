-- Prove2me | solution 1 for GlobalTheory.SeqCx.RowLink.append_mem_splitSeq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:18.861914+00:00
-- url     : https://prove2.me/submissions/2cc94da2-b595-4dac-947e-b8b2ae02ff98

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn
import Theorems.hex_68.hex_f5.Thm_GlobalTheory_SeqCx_RowLink_mem_splitSeq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.RowLink
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.SeqCx.RowLink
theorem _root_.solution (l₁ l₂ : List ((Fin N → R) × (Fin N → R))) :
    l₁ ++ l₂ ∈ splitSeq R N ↔
      l₁ ∈ splitSeq R N ∧ l₂ ∈ splitSeq R N ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, Orth a b := by
  rw [mem_splitSeq_iff, mem_splitSeq_iff, mem_splitSeq_iff, List.pairwise_append]
  constructor
  · rintro ⟨h1, p1, p2, p3⟩
    exact ⟨⟨fun y hy => h1 y (List.mem_append.mpr (Or.inl hy)), p1⟩,
      ⟨fun y hy => h1 y (List.mem_append.mpr (Or.inr hy)), p2⟩, p3⟩
  · rintro ⟨⟨h1, p1⟩, ⟨h2, p2⟩, p3⟩
    exact ⟨fun y hy => (List.mem_append.mp hy).elim (h1 y) (h2 y), p1, p2, p3⟩
end GlobalTheory.SeqCx.RowLink
