-- Prove2me | solution 1 for GlobalTheory.QuadSymbol.NormIndex.isSquare_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T15:29:48.071801+00:00
-- url     : https://prove2.me/submissions/590b4829-b820-4167-8bdd-6beb1a5d050e

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitMulSqQuadraticDefectStep
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSubSqLtOneOfTwoLtOne
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_QuadSymbol_NormIndex_ne_zero_of_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing
open scoped WithZero
open GlobalTheory GlobalTheory.QuadSymbol
open GlobalTheory.QuadSymbol.NormIndex
variable {K : Type} [Field K]
variable (w : Valuation K ℤᵐ⁰)
namespace GlobalTheory.QuadSymbol.NormIndex
theorem _root_.solution (hsq : ∀ x : K, w (x - 1) < w 4 → IsSquare x) {u s : K} (hs : w s = 1)
    (h : w (u - s ^ 2) < w 4) : IsSquare u := by
  have hs0 := ne_zero_of_one w hs
  have h1 : IsSquare (u / s ^ 2) := by
    refine hsq _ ?_
    rw [div_sub_one (pow_ne_zero 2 hs0), map_div₀, map_pow, hs, one_pow, div_one]; exact h
  rw [← div_mul_cancel₀ u (pow_ne_zero 2 hs0)]
  exact h1.mul (IsSquare.sq _)
end GlobalTheory.QuadSymbol.NormIndex
