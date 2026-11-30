-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.partialSum_sub_mean_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:24:40.102965+00:00
-- url     : https://prove2.me/submissions/49a6c918-56d3-43ea-baca-ae77d34b59c0

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_85.hex_a5.Def_Development_WeilBound_CoreStatements_FlagImmersions_PartialSumOrderedBounds
import Definitions.hex_b6.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DominantPartialSumBounds
import Theorems.hex_1d.hex_06.Thm_RootFieldNumerics_partial_sum_ordered_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ∀ (N j : ℕ) (u : Fin N → ℝ), j ≤ N → 0 < N → (∀ a b : Fin N, a ≤ b → u b ≤ u a) → 0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ∧ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ≤ ∑ i, |u i| ∧ |∑ i, u i| ≤ ∑ i, |u i| :=
  RootFieldNumerics.partial_sum_ordered_bounds
end GlobalTheory.CompanionTheory.Ar.Top
