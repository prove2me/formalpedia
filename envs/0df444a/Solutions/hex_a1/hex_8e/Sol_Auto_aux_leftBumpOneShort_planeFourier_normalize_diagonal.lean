-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_planeFourier_normalize_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:24.860857+00:00
-- url     : https://prove2.me/submissions/a7b9ea53-4ada-4c87-99ba-9fd70ebbb4a4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ℝ) (hD : 0 < D) (M : RealPlane → ℝ)
    (m : ℕ) (xi : ℝ)
    (hraw : ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier M (WithLp.toLp 2 ![z, -z])) xi‖ ≤ D) :
    ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier (fun v => D⁻¹ * M v)
        (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1 := by
  have hformula :
      (fun z : ℝ => aux_planeFourier (fun v => D⁻¹ * M v)
        (WithLp.toLp 2 ![z, -z])) =
      fun z => (D⁻¹ : ℂ) * aux_planeFourier M (WithLp.toLp 2 ![z, -z]) := by
    funext z
    rw [aux_leftBumpOneShort_planeFourier_const_mul]
    norm_cast
  rw [hformula, iteratedDeriv_const_mul_field, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  calc
    D⁻¹ * ‖iteratedDeriv m
        (fun z : ℝ => aux_planeFourier M (WithLp.toLp 2 ![z, -z])) xi‖ ≤
        D⁻¹ * D :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hD.le)
    _ = 1 := by field_simp [ne_of_gt hD]
end Auto
