-- Prove2me | solution 1 for GlobalTheory.T.fourier_coefficient_exponential_decay_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:19.395048+00:00
-- url     : https://prove2.me/submissions/292cfd1f-c5ba-40ec-8f93-aa5e374bf66f

import Mathlib
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocalStatement
import Theorems.hex_f3.hex_c0.Thm_GlobalTheory_FamilyFourier_Decay_exists_nhds_norm_coef_mul_ch_le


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) → (∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P) → ∀ b₀ ∈ U, ∀ z₀ : Fin g → ℂ, ∃ t ∈ nhds ((b₀, z₀) : Pt E g), ∃ C : ℝ, ∀ n : Fin g → ℤ, ∀ P ∈ t, ‖coef h n P.1 * ch n P.2‖ ≤ C * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) := by
  first | exact @GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le | exact GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le | (intros; apply GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le <;> assumption)
end _root_.GlobalTheory.T
