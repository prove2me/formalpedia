-- Prove2me | solution 1 for GlobalTheory.SeqCx.RowLink.mem_splitSeq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:31:00.239777+00:00
-- url     : https://prove2.me/submissions/575604a2-b7aa-434e-8d08-c19d119b05f0

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn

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
theorem _root_.solution (l : List ((Fin N → R) × (Fin N → R))) :
    l ∈ splitSeq R N ↔ (∀ y ∈ l, y.2 ⬝ᵥ y.1 = 1) ∧ l.Pairwise Orth := by
  simp only [splitSeq, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, List.pairwise_iff_get.mpr fun i j hij => ⟨?_, ?_⟩⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
      simpa using h i i
    · simpa [Fin.ne_of_lt hij] using h i j
    · simpa [(Fin.ne_of_lt hij).symm] using h j i
  · rintro ⟨h1, h2⟩ i j
    have hp := List.pairwise_iff_get.mp h2
    rcases lt_trichotomy i j with hij | rfl | hij
    · simpa [Fin.ne_of_lt hij] using (hp i j hij).1
    · simpa using h1 _ (List.get_mem l i)
    · simpa [(Fin.ne_of_lt hij).symm] using (hp j i hij).2
end GlobalTheory.SeqCx.RowLink
