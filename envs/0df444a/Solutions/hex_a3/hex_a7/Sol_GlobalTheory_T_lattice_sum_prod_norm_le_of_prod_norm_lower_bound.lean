-- Prove2me | solution 1 for GlobalTheory.T.lattice_sum_prod_norm_le_of_prod_norm_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:47.018171+00:00
-- url     : https://prove2.me/submissions/ca1b20c2-0b02-4411-8d33-1df4bac4191a

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
import Mathlib
import Definitions.hex_dc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBoundStatement
import Theorems.hex_e2.hex_89.Thm_GlobalTheory_ProdNormSum_lattice_sum_le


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ) (Λ : AddSubgroup (ι → EuclideanSpace ℂ (Fin n))) (R : ℝ), 1 ≤ n → 1 < R → (∀ w ∈ Λ, w ≠ 0 → R ≤ ∏ τ, ‖w τ‖) → ∀ s : Finset (ι → EuclideanSpace ℂ (Fin n)), (∀ w ∈ s, w ∈ Λ ∧ w ≠ 0) → ∑ w ∈ s, ∏ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹ ≤ Real.exp ((6 * n + 9) * Fintype.card ι) / R := by
  first | exact @GlobalTheory.ProdNormSum.lattice_sum_le | exact GlobalTheory.ProdNormSum.lattice_sum_le | (intros; apply GlobalTheory.ProdNormSum.lattice_sum_le <;> assumption)
end _root_.GlobalTheory.T
