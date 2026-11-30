-- Prove2me | solution 1 for Auto.aux_raw_approximate_identity_error_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:01.359417+00:00
-- url     : https://prove2.me/submissions/81a3dccc-4d4b-4171-8851-67354ede932b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_1d.hex_eb.Thm_Auto_aux_sd_integrable_shear_difference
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
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ =>
      aux_realConvolution f (aux_realRescaled t psi) x - f x) := by
  have hD : Integrable (fun z : ℝ × ℝ =>
      psi z.2 * (f (z.1 - t * z.2) - f z.1)) :=
    aux_sd_integrable_shear_difference f psi hf hfm hpsi hpsim t
  have hSlice : Integrable (fun x : ℝ => ∫ y : ℝ,
      psi y * (f (x - t * y) - f x)) := by
    simpa only [Measure.volume_eq_prod] using hD.integral_prod_left
  convert hSlice using 1
  funext x
  rw [aux_realConvolution_swap,
    aux_scaled_convolution_eq_shear f psi hf hfm hpsi hpsim C hC hmass t ht x]
end Auto
