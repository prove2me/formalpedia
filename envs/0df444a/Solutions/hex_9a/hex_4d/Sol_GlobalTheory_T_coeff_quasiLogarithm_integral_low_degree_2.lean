-- Prove2me | solution 2 for GlobalTheory.T.coeff_quasiLogarithm_integral_low_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:24.83982+00:00
-- url     : https://prove2.me/submissions/adeb36ed-c3a7-404a-9d55-ff554b4be2b8

import Mathlib
import Definitions.hex_33.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffQuasiLogarithmIntegralLowDegree
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffQuasiLogarithmIntegralLowDegreeStatement
import Theorems.hex_09.hex_37.Thm_GlobalTheory_QLogInt_coeff_integral_of_QL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ l : MvPowerSeries (Fin d) Q, QL μ ⊤ l → ∀ α : Fin d →₀ ℕ, α.degree ≤ p → (∀ i, α ≠ Finsupp.single i p) → ∃ b : B, coeff α l = algebraMap B Q b := by
  first | exact @GlobalTheory.QLogInt.coeff_integral_of_QL | exact GlobalTheory.QLogInt.coeff_integral_of_QL | (intros; apply GlobalTheory.QLogInt.coeff_integral_of_QL <;> assumption)
end _root_.GlobalTheory.T
