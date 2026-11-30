-- Prove2me | solution 1 for Auto.meanFourScaleGaussianKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:54:01.737514+00:00
-- url     : https://prove2.me/submissions/9dc4247d-0130-4d0b-8bc3-4d5e6dba12ba

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_d5.hex_82.Thm_Auto_gaussianBumpDecomposition
public import Theorems.hex_13.hex_7d.Thm_Auto_aux_fourScaleGaussian_varRho0_rescale
public import Theorems.hex_11.hex_e6.Thm_Auto_aux_fourScaleGaussian_varRho1_rescale
public import Theorems.hex_f4.hex_fd.Thm_Auto_aux_fourScaleGaussian_varRho2_rescale
public import Theorems.hex_8b.hex_c6.Thm_Auto_aux_fourScaleGaussian_t_lower_bound
public import Theorems.hex_7f.hex_10.Thm_Auto_aux_fourScaleGaussian_normalized_parameters
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_fd.hex_fd.Thm_Auto_fourScaleGaussianKernel
public import Theorems.hex_58.hex_7c.Thm_Auto_aux_mean_rescaled_difference
public import Theorems.hex_1b.hex_7b.Thm_Auto_aux_mean_gaussian_rescaled_difference
public import Theorems.hex_10.hex_f0.Thm_Auto_aux_mean_second_tilde_base_difference
public import Theorems.hex_6d.hex_77.Thm_Auto_aux_mean_half_scale_compare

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
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hlambdaEq : lambdaPlus = 2 * lambdaMinus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x y : ℝ,
        ‖fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
          c * C_meanFourScaleGaussianKernel N *
            min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
              (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
  rcases hscales with ⟨hscale0, hscale1, hscale2⟩
  let betaMinus : ℝ := muMinus * Real.sqrt |nu| / lambdaMinus
  let beta : ℝ := muMinus * Real.sqrt |nu| / lambdaPlus
  let a : ℝ := lambdaMinus / lambdaPlus
  let t : ℝ := Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus
  rcases aux_fourScaleGaussian_normalized_parameters
    hmuMinus hlambdaMinus hlambdaPlus hscale0 hscale1 hnu with
    ⟨hbetaMinus0, hbetaMinusOne, hbeta0, hbetaOne, hbetaPos, hbetaLeA, haOne⟩
  have hbetaMinus0' : 0 ≤ betaMinus := by simpa only [betaMinus] using hbetaMinus0
  have hbetaMinusOne' : betaMinus ≤ 1 := by simpa only [betaMinus] using hbetaMinusOne
  have hbeta0' : 0 ≤ beta := by simpa only [beta] using hbeta0
  have hbetaOne' : beta ≤ 1 := by simpa only [beta] using hbetaOne
  have hbetaPos' : 0 < beta := by simpa only [beta] using hbetaPos
  have hbetaLeA' : beta ≤ a := by simpa only [beta, a] using hbetaLeA
  have haOne' : a ≤ 1 / 2 := by simpa only [a] using haOne
  have haHalf : a = 1 / 2 := by
    dsimp [a]
    rw [hlambdaEq]
    field_simp [hlambdaMinus.ne']
  have ht : Real.sqrt 3 / 2 ≤ t := by
    simpa only [t] using
      aux_fourScaleGaussian_t_lower_bound hmuMinus hmuPlus hlambdaMinus hlambdaPlus
        hscale0 hscale1 hscale2
  let K : ℝ := C_meanValueBumpEstimate N
  let G : ℝ := aux_maxUpTo C_gaussianBumpEstimate N
  let S : ℝ := aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N
  have hK : 0 ≤ K := by
    dsimp [K, C_meanValueBumpEstimate]
    positivity
  have hG : 0 ≤ G := by
    dsimp [G]
    exact (aux_C_gaussianBumpEstimate_nonneg 0).trans
      (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
  have hS : 0 ≤ S := by
    dsimp [S]
    have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
      simpa using aux_C_secondGaussianEstimate_nonneg 0
    exact hzero.trans
      (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) (Nat.zero_le _))
  have hKG : 0 ≤ K * (c * G) := mul_nonneg hK (mul_nonneg hc.le hG)
  have hKS : 0 ≤ K * (c * S) := mul_nonneg hK (mul_nonneg hc.le hS)
  have h0eq := aux_fourScaleGaussian_varRho0_rescale phiHat muMinus lambdaMinus nu hlambdaMinus.ne'
  have h1eq := aux_fourScaleGaussian_varRho1_rescale phiHat muMinus lambdaPlus nu hlambdaPlus.ne'
  have h2eq := aux_fourScaleGaussian_varRho2_rescale phiHat muMinus muPlus lambdaMinus lambdaPlus nu
    hlambdaPlus.ne'
  have h0raw (x y : ℝ) :
      ‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x‖ ≤
        K * (c * G) * min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
          (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x) := by
    rw [h0eq]
    simpa only [K, G] using
      aux_mean_gaussian_rescaled_difference N hN c betaMinus lambdaMinus phiHat hc hbetaMinus0'
        hbetaMinusOne' hlambdaMinus hphi hsupp hphiBound x y
  have h1raw (x y : ℝ) :
      ‖fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x‖ ≤
        K * (c * G) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
    rw [h1eq]
    let F : ℝ → ℂ := FourierTransformInv.fourierInv (fun xi : ℝ => gaussianBumpQuotient
      (muMinus * Real.sqrt |nu| / lambdaPlus) phiHat (lambdaPlus * xi))
    change ‖-F (x + y) - -F x‖ ≤ _
    have hneg : -F (x + y) - -F x = -(F (x + y) - F x) := by ring
    rw [hneg, norm_neg]
    simpa [F, K, G, beta] using
      aux_mean_gaussian_rescaled_difference N hN c beta lambdaPlus phiHat hc hbeta0'
        hbetaOne' hlambdaPlus hphi hsupp hphiBound x y
  have h2frequency :
      (fun xi : ℝ => secondGaussianMultiplier phiHat beta a t nu (lambdaPlus * xi)) =
        (fun xi : ℝ => (fun z : ℝ => secondGaussianMultiplier phiHat beta a t nu (2 * z))
          (lambdaMinus * xi)) := by
    funext xi
    rw [hlambdaEq]
    congr 1
    ring
  have h2raw (x y : ℝ) :
      ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        K * (c * S) * min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
          (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x) := by
    rw [h2eq, h2frequency]
    simpa only [K, S] using aux_mean_rescaled_difference N
      (fun z : ℝ => secondGaussianMultiplier phiHat beta a t nu (2 * z)) lambdaMinus
      (C_meanValueBumpEstimate N *
        (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N))
      hlambdaMinus
      (fun u v => aux_mean_second_tilde_base_difference c N hN phi phiHat hphiW0 hphiHat hc
        beta a t nu hbetaPos' hbetaLeA' haOne' haHalf ht hnu hplateau hphi hsupp hphiBound u v) x y
  have h0 (x y : ℝ) :
      ‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x‖ ≤
        4 * K * (c * G) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
    calc
      ‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
          fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x‖ ≤
        K * (c * G) * (min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
          (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x)) := by
          convert h0raw x y using 1; ring
      _ ≤ K * (c * G) *
          (4 * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
            (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x)) :=
          mul_le_mul_of_nonneg_left
            (aux_mean_half_scale_compare N hlambdaMinus hlambdaPlus hlambdaEq) hKG
      _ = 4 * K * (c * G) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by ring
  have h2 (x y : ℝ) :
      ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        4 * K * (c * S) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
    calc
      ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        K * (c * S) * (min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
          (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x)) := by
          convert h2raw x y using 1; ring
      _ ≤ K * (c * S) *
          (4 * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
            (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x)) :=
          mul_le_mul_of_nonneg_left
            (aux_mean_half_scale_compare N hlambdaMinus hlambdaPlus hlambdaEq) hKS
      _ = 4 * K * (c * S) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by ring
  have hmem := (fourScaleGaussianKernel c N hN phi phiHat hphiW0 hphiHat hc hsupp hplateau hphi
    hphiBound muMinus muPlus lambdaMinus lambdaPlus nu hmuMinus hmuPlus hlambdaMinus hlambdaPlus
    ⟨hscale0, hscale1, hscale2⟩ hnu).1
  refine ⟨hmem, ?_⟩
  intro x y
  have hdecompEq := (gaussianBumpDecomposition phi phiHat hphiW0 hphiHat hsupp hplateau
    hmuMinus hmuPlus hlambdaMinus hlambdaPlus ⟨hscale0, hscale1, hscale2⟩ hnu).2
  have hdecomp (z : ℝ) :
      fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu z =
        (fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu z +
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu z) +
          fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu z := by
    simpa only [Pi.add_apply] using congrFun hdecompEq z
  have hd :
      fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
        fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x =
      ((fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
          fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x) +
        (fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x)) +
        (fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x) := by
    rw [hdecomp (x + y), hdecomp x]
    ring
  rw [hd]
  calc
    ‖(fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x +
      (fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x)) +
      (fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x)‖ ≤
      ‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x +
        (fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x)‖ +
        ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ :=
        norm_add_le _ _
    _ ≤ (‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu (x + y) -
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x‖ +
      ‖fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu (x + y) -
        fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x‖) +
        ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (4 * K * (c * G) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
        (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) +
      K * (c * G) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
        (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x)) +
        4 * K * (c * S) * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) :=
        add_le_add (add_le_add (h0 x y) (h1raw x y)) (h2 x y)
    _ = c * C_meanFourScaleGaussianKernel N *
        min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
          (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by
      dsimp [C_meanFourScaleGaussianKernel, K, G, S]
      ring
end Auto
