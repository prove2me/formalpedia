-- Prove2me | solution 1 for GlobalTheory.T.besselUnitary_haar_transport_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:14.289183+00:00
-- url     : https://prove2.me/submissions/4c487a39-f352-45ba-89e5-7a82fa6fbe79

import Mathlib
import Definitions.hex_0b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonal
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cf.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonalStatement
import Theorems.hex_70.hex_69.Thm_GlobalTheory_HaarTransport_haar_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (μG : Measure (Mt k r)) (ε : Fin (2 * r + k + 1) → Bool) (P : Mat k r), IsHaarOn (GG k r) μG → IsUnit P.det → Pᴴ * Formalism.REAL.Jm ε * P = Hpk k r → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ φ : Mt k r → ℝ≥0∞, Measurable φ → ∫⁻ y, φ (Matrix.of.symm (P⁻¹ * umat y * P)) ∂(Formalism.REAL.muG ε) = c * ∫⁻ x, φ x ∂μG := by
  first | exact @GlobalTheory.HaarTransport.haar_transport | exact GlobalTheory.HaarTransport.haar_transport | (intros; apply GlobalTheory.HaarTransport.haar_transport <;> assumption)
end _root_.GlobalTheory.T
