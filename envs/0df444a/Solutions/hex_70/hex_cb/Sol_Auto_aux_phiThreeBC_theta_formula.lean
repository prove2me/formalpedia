-- Prove2me | solution 1 for Auto.aux_phiThreeBC.theta_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:55:32.433841+00:00
-- url     : https://prove2.me/submissions/228597a7-1f86-4a68-a68d-3b46b17e042a

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_f4.hex_ba.Thm_Auto_aux_phiThreeBC_rescale_integrable
public import Theorems.hex_68.hex_d2.Thm_Auto_aux_phiThreeBC_fourier_sub
public import Theorems.hex_1e.hex_ad.Thm_Auto_aux_phiThreeBC_rescale_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) xi =
      F b xi - F b (2 * xi) := by
  rw [show (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) =
      (fun x : ℝ ↦ (((fun y ↦ b.phi0 y) x -
        aux_realRescaled 2 (fun y ↦ b.phi0 y) x : ℝ) : ℂ)) by rfl,
    fourier_sub _ _ b.phi0.integrable (rescale_integrable b.phi0 2 (by norm_num)),
    rescale_fourier 2 (by norm_num)]
  rfl
end Auto.aux_phiThreeBC
