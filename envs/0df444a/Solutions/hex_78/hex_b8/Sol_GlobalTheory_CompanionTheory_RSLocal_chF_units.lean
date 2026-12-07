-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLocal.chF_units
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:36.329971+00:00
-- url     : https://prove2.me/submissions/8e1e1435-6c78-4725-a294-3c7331185d89

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (c : Fˣ →* ℂˣ) (s : ℂ) (u : Fˣ) :
    chF c s u * mp u 1 = ((c u : ℂˣ) : ℂ) * ((modulus (u : F) : ℝ) : ℂ) ^ (s + 1) := by 
  have hu_ne : modulus (u : F) ≠ 0 := fun h0 => by
    have h1 : modulus (u : F) * modulus (u : F)⁻¹ = 1 := by
      rw [← modulus_mul, mul_inv_cancel₀ u.ne_zero, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  simp only [chF, u.ne_zero, dif_neg, not_false_eq_true, Units.mk0_val, mp, mul_assoc]
  congr 1
  exact (Complex.cpow_add s 1 (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hu_ne))).symm
