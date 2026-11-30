-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:32.372672+00:00
-- url     : https://prove2.me/submissions/14b3ae18-bfc4-453d-bf25-f0831651dcc5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate
public import Theorems.hex_85.hex_d1.Thm_Auto_aux_diagonalSquareRoot_gaussianRescale_bound
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d1.hex_c7.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_13.hex_ec.Thm_Auto_aux_diagonalSquareRoot_rhoScale_deriv_bound
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) (hsigma_r : sigma ≤ r) :
    |∫ y : ℝ, gaussianRescale sigma y *
        deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
      C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2 *
        r⁻¹ * scaledBracketBump 2 r x := by
  let b : ℝ → ℝ := fun y => scaledBracketBumpReal 2 r (x - y)
  let c : ℝ → ℝ := fun y => scaledBracketBumpReal 2 sigma y
  let K : ℝ := C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * r⁻¹
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 0 2)
        (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2))
      (inv_nonneg.mpr hr.le)
  have hbcInt : Integrable (fun y : ℝ => b y * c y) := by
    simpa [b, c] using
      aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable r sigma x hr hsigma
  have hmajorInt : Integrable (fun y : ℝ => K * (b y * c y)) := hbcInt.const_mul K
  have hpoint (y : ℝ) :
      |gaussianRescale sigma y * deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
        K * (b y * c y) := by
    have hgaussNonneg : 0 ≤ gaussianRescale sigma y := by
      unfold gaussianRescale
      exact mul_nonneg (inv_nonneg.mpr hsigma.le) (aux_gaussian_pos _).le
    have hgauss := aux_diagonalSquareRoot_gaussianRescale_bound sigma y hsigma 2
    rw [abs_of_nonneg hgaussNonneg] at hgauss
    have hgauss' : gaussianRescale sigma y ≤ C_gaussianBumpDecay 0 2 * c y := by
      simpa [c] using hgauss.trans_eq (congrArg (fun z => C_gaussianBumpDecay 0 2 * z)
        (aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq sigma y).symm)
    have hdriv := aux_diagonalSquareRoot_rhoScale_deriv_bound (r := r) (x := x - y) hr
    have hdriv' : |deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
        C_gaussianBumpDecay 1 2 * r⁻¹ * b y := by
      simpa [b] using hdriv.trans_eq (congrArg
        (fun z => C_gaussianBumpDecay 1 2 * r⁻¹ * z)
        (aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq r (x - y)).symm)
    have hright : 0 ≤ C_gaussianBumpDecay 1 2 * r⁻¹ * b y := by
      apply mul_nonneg
      · exact mul_nonneg (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
          (inv_nonneg.mpr hr.le)
      · dsimp [b]
        exact aux_scaledBracketBumpReal_nonneg _ _ _ hr
    rw [abs_mul, abs_of_nonneg hgaussNonneg]
    calc
      gaussianRescale sigma y * |deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
          gaussianRescale sigma y * (C_gaussianBumpDecay 1 2 * r⁻¹ * b y) :=
        mul_le_mul_of_nonneg_left hdriv' hgaussNonneg
      _ ≤ (C_gaussianBumpDecay 0 2 * c y) *
          (C_gaussianBumpDecay 1 2 * r⁻¹ * b y) :=
        mul_le_mul_of_nonneg_right hgauss' hright
      _ = K * (b y * c y) := by
        dsimp [K]
        ring
  have hnorm : |∫ y : ℝ, gaussianRescale sigma y *
      deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
      ∫ y : ℝ, K * (b y * c y) := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le
        (f := fun y : ℝ => gaussianRescale sigma y *
          deriv (aux_diagonalSquareRoot_rhoScale r) (x - y))
        hmajorInt (ae_of_all _ hpoint))
  have hbcnon (y : ℝ) : 0 ≤ b y * c y := by
    dsimp [b, c]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hr)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hsigma)
  have hbcIntNon : 0 ≤ ∫ y : ℝ, b y * c y := integral_nonneg hbcnon
  have hEq : (∫ y : ℝ, b y * c y) =
      ∫ y : ℝ, scaledBracketBumpReal 2 r (x - y) *
        scaledBracketBumpReal 2 sigma (0 - y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [b, c]
    rw [show 0 - y = -y by ring, aux_scaledBracketBumpReal_neg]
  have htwo := twoBumpEstimate x 0 r sigma 2 2 hr hsigma hsigma_r
    (by norm_num) (by norm_num)
  have hbcBound : ∫ y : ℝ, b y * c y ≤
      C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x := by
    calc
      ∫ y : ℝ, b y * c y = |∫ y : ℝ, b y * c y| := (abs_of_nonneg hbcIntNon).symm
      _ = |∫ y : ℝ, scaledBracketBumpReal 2 r (x - y) *
          scaledBracketBumpReal 2 sigma (0 - y)| := by rw [hEq]
      _ ≤ C_twoBumpEstimate 2 2 * scaledBracketBumpReal (min 2 2) r (x - 0) := htwo
      _ = C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x := by norm_num
  calc
    |∫ y : ℝ, gaussianRescale sigma y *
        deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
        ∫ y : ℝ, K * (b y * c y) := hnorm
    _ = K * ∫ y : ℝ, b y * c y := by rw [integral_const_mul]
    _ ≤ K * (C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x) :=
      mul_le_mul_of_nonneg_left hbcBound hK
    _ = C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2 *
        r⁻¹ * scaledBracketBump 2 r x := by
      rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      dsimp [K]
      ring
end Auto
