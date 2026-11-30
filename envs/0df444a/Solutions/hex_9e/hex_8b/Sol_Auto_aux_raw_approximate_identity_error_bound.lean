-- Prove2me | solution 1 for Auto.aux_raw_approximate_identity_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:07:29.368128+00:00
-- url     : https://prove2.me/submissions/77b9b5f4-87f5-4f79-baa6-fd183cc0d21f

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ed.hex_ba.Thm_Auto_aux_scaled_convolution_eq_shear
public import Theorems.hex_c0.hex_de.Thm_Auto_aux_realConvolution_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ‖aux_realConvolution f (aux_realRescaled t psi) x - f x‖ ≤
      2 * C * ∫ y : ℝ, ‖psi y‖ := by
  have hShift : Integrable (fun y : ℝ => f (x - t * y) * psi y) := by
    have hshiftMeas : AEStronglyMeasurable (fun y : ℝ => f (x - t * y)) :=
      (hfm.comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
    have hbound : ∀ᵐ y : ℝ, ‖f (x - t * y)‖ ≤ C := by
      filter_upwards [] with y
      simpa [Real.norm_eq_abs] using hC (x - t * y)
    simpa [mul_comm] using hpsi.bdd_mul hshiftMeas hbound
  have hConst : Integrable (fun y : ℝ => f x * psi y) := hpsi.const_mul (f x)
  have hShear : Integrable (fun y : ℝ => psi y * (f (x - t * y) - f x)) := by
    convert hShift.sub hConst using 1
    funext y
    change psi y * (f (x - t * y) - f x) =
      f (x - t * y) * psi y - f x * psi y
    ring
  have hMajorant : Integrable (fun y : ℝ => (2 * C) * ‖psi y‖) :=
    hpsi.norm.const_mul _
  rw [aux_realConvolution_swap,
    aux_scaled_convolution_eq_shear f psi hf hfm hpsi hpsim C hC hmass t ht x]
  calc
    ‖∫ y : ℝ, psi y * (f (x - t * y) - f x)‖ ≤
        ∫ y : ℝ, ‖psi y * (f (x - t * y) - f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (2 * C) * ‖psi y‖ := by
      apply integral_mono hShear.norm hMajorant
      intro y
      change ‖psi y * (f (x - t * y) - f x)‖ ≤ (2 * C) * ‖psi y‖
      rw [norm_mul]
      calc
        ‖psi y‖ * ‖f (x - t * y) - f x‖ ≤ ‖psi y‖ * (2 * C) := by
          gcongr
          calc
            ‖f (x - t * y) - f x‖ ≤ ‖f (x - t * y)‖ + ‖f x‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add
              (by simpa [Real.norm_eq_abs] using hC (x - t * y))
              (by simpa [Real.norm_eq_abs] using hC x)
            _ = 2 * C := by ring
        _ = (2 * C) * ‖psi y‖ := by ring
    _ = 2 * C * ∫ y : ℝ, ‖psi y‖ := by
      rw [integral_const_mul]
end Auto
