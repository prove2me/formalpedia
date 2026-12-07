-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.ePow_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:54:54.738268+00:00
-- url     : https://prove2.me/submissions/143a7bf2-04a6-4ffd-bf73-6a6e575e5be7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (a : ℝ) (x y : F) : ePow a (x * y) = ePow a x * ePow a y := by 
  by_cases hx : x = 0
  · simp [ePow, hx]
  · by_cases hy : y = 0
    · simp [ePow, hy]
    · simp only [ePow, mul_eq_zero, hx, hy, or_self, if_false, modulus_mul, NNReal.coe_mul,
        Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
