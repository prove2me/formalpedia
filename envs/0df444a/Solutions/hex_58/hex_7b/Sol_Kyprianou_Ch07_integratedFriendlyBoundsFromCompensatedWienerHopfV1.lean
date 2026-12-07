-- Prove2me | solution 1 for Kyprianou.Ch07.integratedFriendlyBoundsFromCompensatedWienerHopfV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T12:31:32.450695+00:00
-- url     : https://prove2.me/submissions/fa03b20a-4405-487a-8790-7f58d0184ddb

import Mathlib
import Theorems.hex_3a.hex_d4.Thm_Kyprianou_Ch07_positiveJumpFirstSecondTailCharacteristicTransformsV1
import Theorems.hex_fb.hex_d6.Thm_Kyprianou_Ch07_finiteDensityFactorProductIdentifiesConvolutionV1
import Theorems.hex_f3.hex_ee.Thm_Kyprianou_Ch07_reflectedDensityCharacteristicTransformV1
import Theorems.hex_f7.hex_a1.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromDensityIdentityV1
import Theorems.hex_23.hex_20.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromSpectralProductV1   -- extra, Proved on the server
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution (ν μ A B : Measure ℝ)
    [SFinite ν] [SFinite μ] [SFinite A] [SFinite B]
    (hν : ν (Iic 0) = 0) (hμ : μ (Iic 0) = 0)
    (hA : A (Iic 0) = 0) (hB : B (Iic 0) = 0)
    (hνm : (∫⁻ z, ENNReal.ofReal (max z 0) ∂ν) < ⊤)
    (hμm : (∫⁻ z, ENNReal.ofReal (max z 0) ∂μ) < ⊤)
    (hAm : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤)
    (hBm : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤)
    (e : NNReal)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, Complex.exp (c*(z:ℂ))-1 ∂ν) *
        (((e:ℝ):ℂ)*c - ∫ z, Complex.exp (-c*(z:ℂ))-1 ∂μ) =
        (∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂A) +
        (∫ z, Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ) ∂B)) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by
  refine Kyprianou.Ch07.integratedFriendlyBoundsFromSpectralProductV1 ν μ A B e hν hμ hA hB hνm hμm hAm hBm ?_
  intro θ
  have hnegν : (∫ z, (1 - Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))) ∂ν)
      = -(∫ z, (Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ)) - 1) ∂ν) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hnegμ : (∫ z, (1 - Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))) ∂μ)
      = -(∫ z, (Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ)) - 1) ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have h := congrArg Neg.neg (hWH θ)
  have hkey : (∫ z, (1 - Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))) ∂ν)
      * (((e:ℝ):ℂ)*((θ:ℂ)*Complex.I) +
          ∫ z, (1 - Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))) ∂μ)
      = -((∫ z, (Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ)) - 1) ∂ν)
        * (((e:ℝ):ℂ)*((θ:ℂ)*Complex.I) -
            ∫ z, (Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ)) - 1) ∂μ)) := by
    rw [hnegν, hnegμ]
    ring
  exact hkey.trans h
