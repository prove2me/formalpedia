-- Prove2me | solution 1 for GlobalTheory.T.exists_holomorphic_period_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:31:51.723968+00:00
-- url     : https://prove2.me/submissions/3ee4bf9c-e5ad-4b39-85e6-73b241afa19a

import Mathlib
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrix
import Mathlib
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrixStatement
import Theorems.hex_da.hex_ab.Thm_GlobalTheory_holomorphic_coordinates_in_holomorphic_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n g : ℕ) (U : Set (Fin n → ℂ)) (E F : (Fin n → ℂ) → Fin g → Fin g → ℂ), DifferentiableOn ℂ E U → DifferentiableOn ℂ F U → (∀ s ∈ U, (Matrix.of fun k i => E s i k).det ≠ 0) → ∃ τ : (Fin n → ℂ) → Fin g → Fin g → ℂ, DifferentiableOn ℂ τ U ∧ ∀ s ∈ U, ∀ j, F s j = ∑ i, τ s i j • E s i := by
  first | exact @GlobalTheory.holomorphic_coordinates_in_holomorphic_frame | exact GlobalTheory.holomorphic_coordinates_in_holomorphic_frame | (intros; apply GlobalTheory.holomorphic_coordinates_in_holomorphic_frame <;> assumption)
end _root_.GlobalTheory.T
