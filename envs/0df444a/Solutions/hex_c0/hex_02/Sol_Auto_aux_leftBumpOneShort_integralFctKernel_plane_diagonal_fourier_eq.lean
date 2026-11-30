-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_integralFctKernel_plane_diagonal_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:39.212165+00:00
-- url     : https://prove2.me/submissions/2954c266-a0da-493d-8bfc-24579b6045d6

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


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (z : ℝ) :
    aux_planeFourier
      (fun v : RealPlane => integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))
      (WithLp.toLp 2 ![z, -z]) =
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * z) *
          FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (-(t * z)) *
            ((t⁻¹ : ℝ) : ℂ) := by
  have hcoord : (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![u 0, u 1]) : ℂ)) =
      fun u => (integralFctKernel (fun x : ℝ => psi x) u : ℂ) := by
    funext u
    congr 1
  rw [aux_planeFourier, hcoord, integralFctKernel_fourier_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  funext t
  congr 3
  ring_nf
end Auto
