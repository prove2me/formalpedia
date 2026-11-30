-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:28.611845+00:00
-- url     : https://prove2.me/submissions/ea64ba0e-2c0e-491c-85a1-9129561888d5

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b3.hex_ce.Thm_Auto_aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound
public import Theorems.hex_8b.hex_7b.Thm_Auto_aux_leftBumpOneShort_phiFour_integralFct_plane_diagonal_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      (2 : ℝ) ^ (2 * k) * (8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2) := by
  let I : ℝ → ℂ := fun x => ∫ t : ℝ in Icc (1 : ℝ) 2,
    FourierTransform.fourier
      (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (t * x) *
      FourierTransform.fourier
        (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (-(t * x)) *
        ((t⁻¹ : ℝ) : ℂ)
  let s : ℝ := (2 : ℝ) ^ (2 * k)
  have hs : 0 ≤ s := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hformula :
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) =
      fun x => (s : ℂ) * I x := by
    funext x
    exact aux_leftBumpOneShort_phiFour_integralFct_plane_diagonal_eq b k x
  rw [hformula, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left
    (aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound b m hm z) hs
end Auto
