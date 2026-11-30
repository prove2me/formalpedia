-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_second_component_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:42:51.010339+00:00
-- url     : https://prove2.me/submissions/867a37e1-9ed6-4cc1-8990-911305b0a64c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_35.hex_fa.Thm_Auto_aux_secondGaussianMultiplier_contDiff
public import Theorems.hex_8e.hex_b9.Thm_Auto_aux_secondGaussianMultiplier_hasCompactSupport
public import Theorems.hex_13.hex_a0.Thm_Auto_aux_secondGaussianMultiplier_l1_bound
public import Theorems.hex_73.hex_44.Thm_Auto_aux_fourScaleGaussian_rescaledSmoothDecay
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phiHat : ℝ → ℂ) (hc : 0 < c) (mu lambda t nu a : ℝ)
    (hmu : 0 < mu) (hmulambda : mu ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv
      (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (a * xi)) x‖ ≤
        c * ((2 : ℝ) ^ N * max (C_secondGaussianEstimate 0)
          (C_secondGaussianEstimate N)) * scaledBracketBump N a x := by
  let R : ℝ → ℂ := secondGaussianMultiplier phiHat mu lambda t nu
  have hlambdaPos : 0 < lambda := hmu.trans_le hmulambda
  have hC0 : 0 ≤ C_secondGaussianEstimate 0 := aux_C_secondGaussianEstimate_nonneg 0
  have hCN : 0 ≤ C_secondGaussianEstimate N := aux_C_secondGaussianEstimate_nonneg N
  have hA : 0 ≤ c * C_secondGaussianEstimate 0 := mul_nonneg hc.le hC0
  have hB : 0 ≤ c * C_secondGaussianEstimate N := mul_nonneg hc.le hCN
  have hphi0 : ContDiff ℝ 0 phiHat := hphi.of_le zero_le
  have hphiBound0 : ∀ m : ℕ, m ≤ 0 → ∀ xi : ℝ,
      ‖iteratedDeriv m phiHat xi‖ ≤ c := by
    intro m hm xi
    exact hphiBound m (hm.trans (Nat.zero_le _)) xi
  have hzero : (∫ xi : ℝ, ‖R xi‖) ≤ c * C_secondGaussianEstimate 0 := by
    simpa only [R, pow_zero, one_mul, iteratedDeriv_zero] using
      aux_secondGaussianMultiplier_l1_bound 0 c phiHat mu lambda t nu hc.le hmu hmulambda
        hlambda ht hnu hplateau hphi0 hsupp hphiBound0
  have hNth : ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (∫ xi : ℝ, ‖iteratedDeriv N R xi‖) ≤ c * C_secondGaussianEstimate N := by
    simpa only [R] using
      aux_secondGaussianMultiplier_l1_bound N c phiHat mu lambda t nu hc.le hmu hmulambda
        hlambda ht hnu hplateau hphi hsupp hphiBound
  obtain ⟨hmem, hbound⟩ := aux_fourScaleGaussian_rescaledSmoothDecay N hN R
    (aux_secondGaussianMultiplier_contDiff N phiHat mu lambda t nu hmu hmulambda hlambda ht
      hplateau hphi)
    (aux_secondGaussianMultiplier_hasCompactSupport phiHat mu lambda t nu hlambdaPos.ne' hsupp)
    (c * C_secondGaussianEstimate 0) (c * C_secondGaussianEstimate N) a hA hB hzero hNth ha
  refine ⟨?_, ?_⟩
  · simpa only [R] using hmem
  · intro x
    have hx := hbound x
    change ‖FourierTransformInv.fourierInv (fun xi : ℝ => R (a * xi)) x‖ ≤ _
    calc
      ‖FourierTransformInv.fourierInv (fun xi : ℝ => R (a * xi)) x‖ ≤
          (2 : ℝ) ^ N * max (c * C_secondGaussianEstimate 0)
            (c * C_secondGaussianEstimate N) * scaledBracketBump N a x := hx
      _ = c * ((2 : ℝ) ^ N * max (C_secondGaussianEstimate 0)
          (C_secondGaussianEstimate N)) * scaledBracketBump N a x := by
        rw [← mul_max_of_nonneg (C_secondGaussianEstimate 0)
          (C_secondGaussianEstimate N) hc.le]
        ring
end Auto
