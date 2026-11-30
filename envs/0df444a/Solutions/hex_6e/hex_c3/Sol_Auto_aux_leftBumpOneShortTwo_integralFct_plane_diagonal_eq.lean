-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_integralFct_plane_diagonal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:33.168585+00:00
-- url     : https://prove2.me/submissions/5dd960db-e6d9-453b-ab93-d3f048802d8e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6f.hex_c7.Thm_Auto_integralFctKernel_fourier_eq
public import Theorems.hex_cc.hex_b5.Thm_Auto_phiFour_T_fourier_pair_eq
public import Theorems.hex_c6.hex_f2.Thm_Auto_tBumpSchwartz_apply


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
      (fun v : RealPlane => integralFctKernel
        (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x)
        (WithLp.toLp 2 ![v.1, v.2]))
      (WithLp.toLp 2 ![z, -z]) =
      ∫ t : ℝ in Icc (1 : ℝ) 2,
        aux_leftBumpOneShortTwo_amplitude b k (t * z) *
          aux_leftBumpOneShortTwo_amplitude b k (-(t * z)) *
          ((t⁻¹ : ℝ) : ℂ) := by
  have hcoord : (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel
        (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x)
        (WithLp.toLp 2 ![u 0, u 1]) : ℂ)) =
      fun u => (integralFctKernel
        (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x) u : ℂ) := by
    funext u
    congr 1
  rw [aux_planeFourier, hcoord, integralFctKernel_fourier_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  funext t
  rw [show t * -z = -(t * z) by ring]
  have hpsi (x : ℝ) :
      (tBumpSchwartz (phiFourSchwartz b k) x : ℂ) =
        ((Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k) x : ℝ) : ℂ) := by
    rw [tBumpSchwartz_apply]
    unfold Auto.aux_sd_T
      Auto.aux_T
      Auto.multiplicationOperatorX
    congr 1
  have hpair := phiFour_T_fourier_pair_eq b k (t * z)
  simpa only [aux_leftBumpOneShortTwo_amplitude, aux_leftBumpOneShortTwo_fourier, hpsi] using
    (show
      FourierTransform.fourier
          (fun x : ℝ => ((Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k) x : ℝ) : ℂ)) (t * z) *
        FourierTransform.fourier
          (fun x : ℝ => ((Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k) x : ℝ) : ℂ)) (-(t * z)) *
          ((t⁻¹ : ℝ) : ℂ) =
        (aux_leftBumpOneShortTwo_amplitude b k (t * z) *
          aux_leftBumpOneShortTwo_amplitude b k (-(t * z))) *
          ((t⁻¹ : ℝ) : ℂ) by
        rw [hpair]
        simp only [aux_leftBumpOneShortTwo_amplitude, aux_leftBumpOneShortTwo_fourier]
        push_cast
        rfl)
end Auto
