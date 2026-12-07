-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.mp_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:59:24.747111+00:00
-- url     : https://prove2.me/submissions/bb1555aa-b0d7-4ec7-aab5-af24f82aa94b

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
theorem solution (a : Fˣ) (v w : ℂ) : mp a (v + w) = mp a v * mp a w := by 
  have ha_ne : modulus (a : F) ≠ 0 := fun h0 => by
    have h1 : modulus (a : F) * modulus (a : F)⁻¹ = 1 := by
      rw [← modulus_mul, mul_inv_cancel₀ a.ne_zero, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  simp only [mp]
  exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr ha_ne))
