-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.chF_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:59:25.221721+00:00
-- url     : https://prove2.me/submissions/60fa0f23-0ed3-45ef-875e-baaa3dac1841

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (c : Fˣ →* ℂˣ) (w : ℂ) (x : F) (d : Fˣ) :
    chF c w (x * d) = chF c w x * ((c d : ℂˣ) : ℂ) * mp d w := by 
  by_cases hx : x = 0
  · simp [chF, hx]
  · have hxd : x * (d : F) ≠ 0 := mul_ne_zero hx d.ne_zero
    have hu : Units.mk0 (x * (d : F)) hxd = Units.mk0 x hx * d := by ext; simp
    simp only [chF, hx, hxd, dif_neg, not_false_eq_true, hu, map_mul, Units.val_mul, mp,
      Units.val_mk0, modulus_mul, NNReal.coe_mul, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
    ring
