-- Prove2me | solution 1 for CVQKD.Components.squeezedThermalOperator_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:56.572213+00:00
-- url     : https://prove2.me/submissions/b7eb2e43-3930-4068-901c-a4fbf20dec6c

import Definitions.hex_49.hex_fb.Def_CVQKD_Components_OffDiagonalGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_ee.hex_82.Def_CVQKD_Components_SqueezedCoherent
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_0b.hex_d8.Thm_CVQKD_Components_twoModeThermalOperator_coherent

noncomputable section

section
/-! The full off-diagonal kernel of the constructed squeezed thermal operator.
The single Gaussian composition is an identity of actual bounded operators. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem squeezedThermal_mixedKernel {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) (u t : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u)
      (squeezingMap z (operator (twoModeThermalOperator r₁ r₂) (twoModeCoherent t))) =
      squeezedThermalMixedKernel r₁ r₂ z u t := by
  rw [twoModeThermalOperator_coherent h₁₀ h₁₁ h₂₀ h₂₁, map_smul,
    inner_smul_right, squeezingMap_coherent hz, squeezedCoherent_kernel hz]
  simp only [twoModeThermalCoherentFactor, squeezingKernel, twoModeAmplitude_norm_sq]
  calc
    _ = (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * (squeezingScale z : ℂ) *
        (Complex.exp
          (((‖(twoModeThermalScale r₁ r₂ t).1‖ ^ 2 + ‖(twoModeThermalScale r₁ r₂ t).2‖ ^ 2 -
            (‖t.1‖ ^ 2 + ‖t.2‖ ^ 2) : ℝ) : ℂ) / 2) *
          Complex.exp
            (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖(twoModeThermalScale r₁ r₂ t).1‖ ^ 2 +
              ‖(twoModeThermalScale r₁ r₂ t).2‖ ^ 2 : ℝ) : ℂ) / 2 +
              z * conj u.1 * conj u.2 - conj z * (twoModeThermalScale r₁ r₂ t).1 *
                (twoModeThermalScale r₁ r₂ t).2 + (squeezingScale z : ℂ) *
                (conj u.1 * (twoModeThermalScale r₁ r₂ t).1 +
                  conj u.2 * (twoModeThermalScale r₁ r₂ t).2))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, squeezedThermalMixedKernel]
      congr 2
      simp only [twoModeThermalScale]
      push_cast
      ring

private theorem optical_composition_integral
    (A B : Space (ABModes 1) →L[ℂ] Space (ABModes 1)) (x y : Space (ABModes 1)) :
    (∫ α, inner ℂ x (A (opticalCoherent α)) * inner ℂ (opticalCoherent α) (B y)
      ∂opticalMeasure (ABModes 1)) = inner ℂ x (A (B y)) := by
  have h := integral_opticalAmplitude_inner (A.adjoint x) (B y)
  simpa only [opticalAmplitude, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left] using h

private theorem squeezedThermalOperator_opticalIntegral {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (operator (squeezedThermalOperator r₁ r₂ z hz) (twoModeCoherent v)) =
      ∫ α, squeezedThermalMixedKernel r₁ r₂ z u (α (0,0), α (0,1)) *
        conj (squeezingKernel z v (α (0,0), α (0,1))) ∂opticalMeasure (ABModes 1) := by
  rw [squeezedThermalOperator_apply]
  change inner ℂ (twoModeCoherent u)
    (((squeezingMap z).comp (operator (twoModeThermalOperator r₁ r₂)))
      ((squeezingMap z).adjoint (twoModeCoherent v))) = _
  rw [← optical_composition_integral
    ((squeezingMap z).comp (operator (twoModeThermalOperator r₁ r₂)))
    (squeezingMap z).adjoint (twoModeCoherent u) (twoModeCoherent v)]
  apply integral_congr_ae
  filter_upwards [] with α
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have ht : opticalCoherent α = twoModeCoherent (α (0,0), α (0,1)) := by
    simp only [twoModeCoherent, twoModeAmplitude_eq]
  rw [ht, squeezedThermal_mixedKernel h₁₀ h₁₁ h₂₀ h₂₁ hz, ← inner_conj_symm,
    squeezingMap_coherent hz, squeezedCoherent_kernel hz]

private theorem squeezedThermal_factorization (r₁ r₂ : ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) (u v t : ℂ × ℂ) :
    squeezedThermalMixedKernel r₁ r₂ z u t * conj (squeezingKernel z v t) =
      ((((1 - r₁) * (1 - r₂) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (squeezedThermalConstant z u v)) *
      twoModeGaussianOffDiagonal (r₁ * r₂) (-z)
        ((squeezingScale z : ℂ) * r₁ * conj u.1) ((squeezingScale z : ℂ) * r₂ * conj u.2)
        ((squeezingScale z : ℂ) * v.1) ((squeezingScale z : ℂ) * v.2) t.1 t.2 := by
  simp only [squeezedThermalMixedKernel, squeezingKernel, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, twoModeGaussianOffDiagonal]
  have hs := squeezingScale_sq hz
  have he :
      (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖t.1‖ ^ 2 + ‖t.2‖ ^ 2 : ℝ) : ℂ) / 2 +
        z * conj u.1 * conj u.2 - conj z * (r₁ : ℂ) * r₂ * t.1 * t.2 +
        (squeezingScale z : ℂ) * ((r₁ : ℂ) * conj u.1 * t.1 + (r₂ : ℂ) * conj u.2 * t.2)) +
      conj (-((‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 + ‖t.1‖ ^ 2 + ‖t.2‖ ^ 2 : ℝ) : ℂ) / 2 +
        z * conj v.1 * conj v.2 - conj z * t.1 * t.2 +
        (squeezingScale z : ℂ) * (conj v.1 * t.1 + conj v.2 * t.2)) =
      squeezedThermalConstant z u v +
        (-(‖t.1‖ : ℂ) ^ 2 - (‖t.2‖ : ℂ) ^ 2 +
          ((r₁ * r₂ : ℝ) : ℂ) * conj (-z) * t.1 * t.2 + (-z) * conj t.1 * conj t.2 +
          ((squeezingScale z : ℂ) * r₁ * conj u.1) * t.1 +
          ((squeezingScale z : ℂ) * r₂ * conj u.2) * t.2 +
          ((squeezingScale z : ℂ) * v.1) * conj t.1 +
          ((squeezingScale z : ℂ) * v.2) * conj t.2) := by
    simp only [squeezedThermalConstant, map_add, map_sub, map_neg, map_mul, map_div₀,
      map_ofNat, Complex.conj_ofReal, starRingEnd_self_apply]
    push_cast
    ring
  have he' := congrArg (fun q : ℂ =>
    (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * (squeezingScale z : ℂ) ^ 2 * Complex.exp q) he
  rw [← hs]
  simp only [Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow] at he' ⊢
  convert he' using 1 <;> ring

private theorem squeezedThermal_exponent (r₁ r₂ : ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (hgap : squeezedThermalGap r₁ r₂ z ≠ 0) (u v : ℂ × ℂ) :
    squeezedThermalConstant z u v +
      (((squeezingScale z : ℂ) * r₁ * conj u.1) * ((squeezingScale z : ℂ) * v.1) +
        ((squeezingScale z : ℂ) * r₂ * conj u.2) * ((squeezingScale z : ℂ) * v.2) +
        (-z) * ((squeezingScale z : ℂ) * r₁ * conj u.1) *
          ((squeezingScale z : ℂ) * r₂ * conj u.2) +
        ((r₁ * r₂ : ℝ) : ℂ) * conj (-z) * ((squeezingScale z : ℂ) * v.1) *
          ((squeezingScale z : ℂ) * v.2)) / (squeezedThermalGap r₁ r₂ z : ℂ) =
    -((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
      (squeezedThermalCoeffA r₁ r₂ z : ℂ) * conj u.1 * v.1 +
      (squeezedThermalCoeffB r₁ r₂ z : ℂ) * conj u.2 * v.2 +
      squeezedThermalCoeffZ r₁ r₂ z * conj u.1 * conj u.2 +
      conj (squeezedThermalCoeffZ r₁ r₂ z) * v.1 * v.2 := by
  have hs :
      (((squeezingScale z : ℂ) * r₁ * conj u.1) * ((squeezingScale z : ℂ) * v.1) +
        ((squeezingScale z : ℂ) * r₂ * conj u.2) * ((squeezingScale z : ℂ) * v.2) +
        (-z) * ((squeezingScale z : ℂ) * r₁ * conj u.1) *
          ((squeezingScale z : ℂ) * r₂ * conj u.2) +
        ((r₁ * r₂ : ℝ) : ℂ) * conj (-z) * ((squeezingScale z : ℂ) * v.1) *
          ((squeezingScale z : ℂ) * v.2)) =
      (squeezingScale z : ℂ) ^ 2 *
        ((r₁ : ℂ) * conj u.1 * v.1 + (r₂ : ℂ) * conj u.2 * v.2 -
          z * (r₁ : ℂ) * r₂ * conj u.1 * conj u.2 -
          (r₁ : ℂ) * r₂ * conj z * v.1 * v.2) := by
    simp only [map_neg, Complex.ofReal_mul]
    ring
  rw [hs, squeezingScale_sq_complex hz]
  simp only [squeezedThermalConstant, squeezedThermalCoeffA, squeezedThermalCoeffB,
    squeezedThermalCoeffZ, Complex.ofReal_div, Complex.ofReal_mul,
    map_div₀, map_mul, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr hgap]
  simp only [squeezedThermalGap, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, oneMode_norm_sq_cast]
  ring
end CVQKD.Components
end

/-! The full off-diagonal kernel of the constructed squeezed thermal operator.
The single Gaussian composition is an identity of actual bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (operator (squeezedThermalOperator r₁ r₂ z hz) (twoModeCoherent v)) =
      squeezedThermalKernel r₁ r₂ z u v := by
  rw [squeezedThermalOperator_opticalIntegral h₁₀ h₁₁ h₂₀ h₂₁ hz]
  simp_rw [squeezedThermal_factorization r₁ r₂ hz]
  rw [integral_const_mul]
  have hm : opticalMeasure (ABModes 1) =
      ENNReal.ofReal ((Real.pi ^ 2)⁻¹) • (volume : Measure (Amplitudes (ABModes 1))) := by
    simp [opticalMeasure, ABModes]
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  change ((((1 - r₁) * (1 - r₂) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (squeezedThermalConstant z u v)) *
    ((((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) * (∫ α : Amplitudes (ABModes 1),
      twoModeGaussianOffDiagonal (r₁ * r₂) (-z)
        ((squeezingScale z : ℂ) * r₁ * conj u.1) ((squeezingScale z : ℂ) * r₂ * conj u.2)
        ((squeezingScale z : ℂ) * v.1) ((squeezingScale z : ℂ) * v.2) (α (0,0)) (α (0,1)))) = _
  rw [integral_oneCopyABCoordinates (fun t => twoModeGaussianOffDiagonal (r₁ * r₂) (-z)
    ((squeezingScale z : ℂ) * r₁ * conj u.1) ((squeezingScale z : ℂ) * r₂ * conj u.2)
    ((squeezingScale z : ℂ) * v.1) ((squeezingScale z : ℂ) * v.2) t.1 t.2),
    integral_twoModeGaussian_offDiagonal (mul_nonneg h₁₀ h₂₀)
      (mul_le_one₀ h₁₁.le h₂₀ h₂₁.le) (by simpa only [norm_neg] using hz)]
  simp only [norm_neg]
  change _ * (_ * (((Real.pi ^ 2 / squeezedThermalGap r₁ r₂ z : ℝ) : ℂ) * _)) = _
  rw [squeezedThermalKernel, ← squeezedThermal_exponent r₁ r₂ hz
    (squeezedThermalGap_pos h₁₀ h₁₁ h₂₀ h₂₁ hz).ne' u v, Complex.exp_add]
  unfold squeezedThermalCoeffC squeezedThermalGap
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
