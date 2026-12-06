-- Prove2me | solution 2 for GlobalTheory.T.invariantDerivation_coeff_eq_zero_of_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:25:21.295666+00:00
-- url     : https://prove2.me/submissions/1b6ff60b-09ac-44c0-a895-43109e180287

import Mathlib
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLt
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Theorems.hex_98.hex_2c.Thm_GlobalTheory_invDer_coeff_eq_zero_of_degree_lt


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ (u : Fin d → R) (F : MvPowerSeries (Fin d) R) (r : ℕ), (∀ α : Fin d →₀ ℕ, α.degree < r + 1 → coeff α F = 0) → ∀ α : Fin d →₀ ℕ, α.degree < r → coeff α (invDer μ u F) = 0 := by
  first | exact @GlobalTheory.invDer_coeff_eq_zero_of_degree_lt | exact GlobalTheory.invDer_coeff_eq_zero_of_degree_lt | (intros; apply GlobalTheory.invDer_coeff_eq_zero_of_degree_lt <;> assumption)
end _root_.GlobalTheory.T
