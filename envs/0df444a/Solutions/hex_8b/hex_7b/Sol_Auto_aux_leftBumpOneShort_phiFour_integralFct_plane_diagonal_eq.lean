-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_phiFour_integralFct_plane_diagonal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:21.284374+00:00
-- url     : https://prove2.me/submissions/50d77813-ad44-46f2-86e0-751da224fef4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_c0.hex_02.Thm_Auto_aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply
public import Theorems.hex_6a.hex_4b.Thm_Auto_phiFour_fourier_pair_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (z : ℝ) :
    aux_planeFourier
      (fun v : RealPlane =>
        integralFctKernel (fun x : ℝ => phiFourSchwartz b k x)
          (WithLp.toLp 2 ![v.1, v.2]))
      (WithLp.toLp 2 ![z, -z]) =
      (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        ∫ t : ℝ in Icc (1 : ℝ) 2,
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (t * z) *
            FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-(t * z)) *
              ((t⁻¹ : ℝ) : ℂ) := by
  rw [aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
    (phiFourSchwartz b k) z, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hpair := phiFour_fourier_pair_eq b k (t * z)
  simpa only [phiFourSchwartz_apply] using (show
    FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) (t * z) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) (-(t * z)) *
          ((t⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        (FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (t * z) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-(t * z)) *
          ((t⁻¹ : ℝ) : ℂ)) by
        rw [hpair]
        ring)
end Auto
