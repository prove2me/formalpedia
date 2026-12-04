-- Prove2me | solution 1 for GlobalTheory.WeberSplit.valuation_intCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:25.552228+00:00
-- url     : https://prove2.me/submissions/c5f09e7d-cafb-464a-9fca-0645a42f8812

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermutedStatement
import Definitions.hex_5d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixesStatement
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrimesOneModNSplitCompletelyWeberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberSplit
namespace GlobalTheory.WeberSplit
theorem _root_.solution (W : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hW : W.valuation p < 1) {d : ℤ}
    (hd : ¬ (p : ℤ) ∣ d) : W.valuation d = 1 := by
  have hle : ∀ m : ℤ, W.valuation (m : ℂ) ≤ 1 := fun m =>
    (W.valuation_le_one_iff _).mpr (intCast_mem W m)
  refine le_antisymm (hle d) (not_lt.mp fun hlt => ?_)
  obtain ⟨u, w, huw⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hd
  have h : (u : ℂ) * (p : ℂ) + (w : ℂ) * (d : ℂ) = 1 := by exact_mod_cast huw
  have h2 : W.valuation ((u : ℂ) * (p : ℂ) + (w : ℂ) * (d : ℂ)) < 1 := by
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc W.valuation (u : ℂ) * W.valuation (p : ℂ) ≤ 1 * W.valuation (p : ℂ) := by
            gcongr; exact hle u
        _ < 1 := by rwa [one_mul]
    · rw [map_mul]
      calc W.valuation (w : ℂ) * W.valuation (d : ℂ) ≤ 1 * W.valuation (d : ℂ) := by
            gcongr; exact hle w
        _ < 1 := by rwa [one_mul]
  rw [h, map_one] at h2
  exact lt_irrefl _ h2
end GlobalTheory.WeberSplit
