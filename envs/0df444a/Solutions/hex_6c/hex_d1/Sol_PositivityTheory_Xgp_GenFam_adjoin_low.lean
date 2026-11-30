-- Prove2me | solution 1 for PositivityTheory.Xgp.GenFam.adjoin_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:45.40636+00:00
-- url     : https://prove2.me/submissions/97c6ef00-3d02-495f-8525-d20a38b0008e

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.GenFam
variable {G : Type} [Field G] {S : Type} {r : S → ℕ}
namespace PositivityTheory.Xgp.GenFam
theorem _root_.solution (F : Type) [Field F] [Algebra F G] (u : ∀ s, Matrix (Fin (r s)) (Fin (r s)) G)
    (h1 : ∀ s a, u s a a = 1) (h0 : ∀ s a b, a < b → u s a b = 0) :
    IntermediateField.adjoin F (Set.range fun q : Σ σ, Fin (r σ) × Fin (r σ) => u q.1 q.2.1 q.2.2) =
      IntermediateField.adjoin F
        (Set.range fun q : Σ σ, {lk : Fin (r σ) × Fin (r σ) // lk.2 < lk.1} => u q.1 q.2.1.1 q.2.1.2) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin.mono _ _ _ ?_)
  · rintro _ ⟨⟨s, a, b⟩, rfl⟩
    show u s a b ∈ IntermediateField.adjoin F _
    rcases lt_trichotomy a b with h | h | h
    · rw [h0 s a b h]; exact zero_mem _
    · rw [h, h1]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨s, (a, b), h⟩, rfl⟩
  · rintro _ ⟨⟨s, ⟨a, b⟩, h⟩, rfl⟩
    exact ⟨⟨s, a, b⟩, rfl⟩
end PositivityTheory.Xgp.GenFam
