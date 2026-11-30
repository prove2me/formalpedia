-- Prove2me | solution 1 for Auto.aux_fourierReal_nMultiplierRho_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:38.076706+00:00
-- url     : https://prove2.me/submissions/3ffbc1e5-702f-4475-a3cf-56832078ea0c

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
public import Theorems.hex_bc.hex_2c.Thm_Auto_aux_fourierReal_re_fourScaleGaussianRho

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        (nMultiplierFourScaleExponent γ) u := by
  let r : ℤ := j + (geometricDelta γ : ℤ)
  let h : ℤ := ι.1.1
  let a : ℤ → ℝ := γ.scales i 1
  have hpow : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
    rw [show h = (h - 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
    ring_nf
  have hmuMinus : 0 < (2 : ℝ) ^ h * a (r - 1) :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 (r - 1)).1
  have hmuPlus : 0 < (2 : ℝ) ^ h * a r :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 r).1
  have hlambdaMinus : 0 < (2 : ℝ) ^ (h - 1) * a r :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 r).1
  have hscales :
      2 * ((2 : ℝ) ^ h * a (r - 1)) ≤ 2 * ((2 : ℝ) ^ (h - 1) * a r) ∧
        2 * ((2 : ℝ) ^ (h - 1) * a r) ≤ (2 : ℝ) ^ h * a r ∧
          (2 : ℝ) ^ h * a r ≤ (2 : ℝ) ^ h * a r := by
    refine ⟨?_, ?_, le_rfl⟩
    · calc
        2 * ((2 : ℝ) ^ h * a (r - 1)) =
            (2 * (2 : ℝ) ^ (h - 1)) * (2 * a (r - 1)) := by rw [hpow]; ring
        _ ≤ (2 * (2 : ℝ) ^ (h - 1)) * a r :=
          mul_le_mul_of_nonneg_left (by
            dsimp [a]
            simpa only [sub_add_cancel] using (γ.scales_spaced i 1 (r - 1)).2)
            (by positivity)
        _ = 2 * ((2 : ℝ) ^ (h - 1) * a r) := by ring
    · rw [hpow]
      apply le_of_eq
      ring
  have hraw := aux_fourierReal_re_fourScaleGaussianRho
    hmuMinus hmuPlus hlambdaMinus hmuPlus hscales
    (nMultiplierFourScaleExponent_memIco γ) u
  have hrepr : nMultiplierRhoComplex γ hkn ι i j =
      fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        (nMultiplierFourScaleExponent γ) := by
    simp [nMultiplierRhoComplex, hzero, hpositive]
  change aux_fourierReal (fun x => (nMultiplierRhoComplex γ hkn ι i j x).re) u = _
  rw [hrepr]
  simpa [r, h, a] using hraw
end Auto
