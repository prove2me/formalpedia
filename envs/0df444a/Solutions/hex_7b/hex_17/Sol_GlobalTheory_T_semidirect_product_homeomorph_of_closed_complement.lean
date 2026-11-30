-- Prove2me | solution 1 for GlobalTheory.T.semidirect_product_homeomorph_of_closed_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:57.790086+00:00
-- url     : https://prove2.me/submissions/9e8ee95a-188f-47d4-a320-7bb7fd72168f

import Mathlib
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplement
import Mathlib
import Definitions.hex_20.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplementStatement
import Theorems.hex_c3.hex_50.Thm_GlobalTheory_CompanionTheory_TopGroup_homeomorph_prod_of_closed_complements


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] (N M : Subgroup Q), IsClosed (N : Set Q) → IsClosed (M : Set Q) → (∀ q, ∃ n ∈ N, ∃ m ∈ M, q = n * m) → (∀ x, x ∈ N → x ∈ M → x = 1) → ∃ Φ : (N × M) ≃ₜ Q, ∀ p, Φ p = (p.1 : Q) * (p.2 : Q) := by
  first | exact @GlobalTheory.CompanionTheory.TopGroup.homeomorph_prod_of_closed_complements | exact GlobalTheory.CompanionTheory.TopGroup.homeomorph_prod_of_closed_complements | (intros; apply GlobalTheory.CompanionTheory.TopGroup.homeomorph_prod_of_closed_complements <;> assumption)
end _root_.GlobalTheory.T
