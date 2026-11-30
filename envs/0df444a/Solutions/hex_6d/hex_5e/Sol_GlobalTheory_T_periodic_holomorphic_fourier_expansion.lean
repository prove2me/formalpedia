-- Prove2me | solution 1 for GlobalTheory.T.periodic_holomorphic_fourier_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:51.820694+00:00
-- url     : https://prove2.me/submissions/4075a418-cbea-46ac-8fe7-1b1500d0d3b9

import Mathlib
import Definitions.hex_82.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansion
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansionStatement
import Theorems.hex_89.hex_fe.Thm_GlobalTheory_FamilyFourier_hasSum_coef_mul_ch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) → (∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P) → ∀ P ∈ cov U g, HasSum (fun n : Fin g → ℤ => coef h n P.1 * ch n P.2) (h P) := by
  first | exact @GlobalTheory.FamilyFourier.hasSum_coef_mul_ch | exact GlobalTheory.FamilyFourier.hasSum_coef_mul_ch | (intros; apply GlobalTheory.FamilyFourier.hasSum_coef_mul_ch <;> assumption)
end _root_.GlobalTheory.T
