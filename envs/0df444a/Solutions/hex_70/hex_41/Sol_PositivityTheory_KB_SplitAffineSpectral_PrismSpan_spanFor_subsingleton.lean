-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.spanFor_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:57:24.186339+00:00
-- url     : https://prove2.me/submissions/7844c9e0-33fd-479d-9681-0df6aa4e7ebc

import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Definitions.hex_47.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton
import Theorems.hex_6c.hex_d9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_altsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution (G : Type) [Group G] [Subsingleton G] : SpanFor G := by
  intro q c hc hd
  obtain ⟨v, hv⟩ : ∃ v, ∀ y, c y = v := ⟨c (fun _ => 1), fun y => congrArg c (Subsingleton.elim _ _)⟩
  rcases Nat.even_or_odd q with hq | hq
  · have h3 : ¬ Even (q + 1 + 2) := by
      rw [Nat.not_even_iff_odd]
      rcases hq with ⟨r, rfl⟩
      exact ⟨r + 1, by ring⟩
    have hd1 := congrFun hd (fun _ => 1)
    simp only [dc, hv, Pi.zero_apply] at hd1
    rw [← Finset.sum_mul, altsum, if_neg h3, one_mul] at hd1
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => 0, fun _ _ _ => rfl, ?_⟩
    funext y
    simp [dc, hv, hd1]
  · have h2 : ¬ Even (q + 2) := by
      rw [Nat.not_even_iff_odd]
      rcases hq with ⟨r, rfl⟩
      exact ⟨r + 1, by ring⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => v, fun _ _ _ => rfl, ?_⟩
    funext y
    simp only [dc, hv, Finset.univ_eq_empty, Finset.sum_empty, Pi.add_apply, Pi.zero_apply, zero_add]
    rw [← Finset.sum_mul, altsum, if_neg h2, one_mul]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
