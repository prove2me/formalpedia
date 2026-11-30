-- Prove2me | solution 1 for Auto.aux_squareRootGaussianDifference_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:22.649972+00:00
-- url     : https://prove2.me/submissions/22f44d15-5012-4e67-8c04-d0933a0e768e

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_5e.hex_f7.Thm_Auto_aux_realInverseFourier_eq_cosineIntegral
public import Theorems.hex_51.hex_24.Thm_Auto_aux_squareRootGaussianDifference_integrable
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_31.hex_69.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_real_of_even
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (ξ : ℝ) :
    aux_fourierReal (squareRootGaussianDifference a ha j) ξ =
      (Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ)) : ℂ) := by
  let f : ℝ → ℝ := fun η =>
    Real.sqrt (Auto.gaussian (a (j - 1) * η) -
      Auto.gaussian (a j * η))
  have hf : Integrable f := by
    simpa only [f] using aux_squareRootGaussianDifference_integrable ha j
  have hfeven : ∀ η : ℝ, f (-η) = f η := by
    intro η
    simp [f, Auto.gaussian]
  have hcont : Continuous f := by
    dsimp [f]
    apply Continuous.sqrt
    exact (gaussian_continuous.comp (continuous_const.mul continuous_id)).sub
      (gaussian_continuous.comp (continuous_const.mul continuous_id))
  have him (x : ℝ) :
      (FourierTransformInv.fourierInv (fun η : ℝ => (f η : ℂ)) x).im = 0 :=
    aux_diagonalSquareRoot_inverseFourier_real_of_even f hf hfeven x
  have hs_eq_inv (x : ℝ) :
      (squareRootGaussianDifference a ha j x : ℂ) =
        FourierTransformInv.fourierInv (fun η : ℝ => (f η : ℂ)) x := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re, squareRootGaussianDifference, f] using
        (aux_realInverseFourier_eq_cosineIntegral hf x).symm
    · simpa only [Complex.ofReal_im] using (him x).symm
  have hinv_eq_fourier :
      FourierTransformInv.fourierInv (fun η : ℝ => (f η : ℂ)) =
        FourierTransform.fourier (fun η : ℝ => (f η : ℂ)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    funext x
    apply Real.fourier_congr_ae
    filter_upwards [] with η
    exact_mod_cast hfeven η
  have hsint : Integrable (fun x : ℝ => (squareRootGaussianDifference a ha j x : ℂ)) := by
    exact (Auto.aux_memW0_integrable_of_addHaar
      (squareRootGaussianDifference_memW0 ha j)).ofReal
  have hfourierint : Integrable (FourierTransform.fourier (fun η : ℝ => (f η : ℂ))) := by
    rw [← hinv_eq_fourier, ← funext hs_eq_inv]
    exact hsint
  have hprofile : FourierTransform.fourier
      (fun x : ℝ => (squareRootGaussianDifference a ha j x : ℂ)) ξ = (f ξ : ℂ) := by
    rw [funext hs_eq_inv]
    exact congrFun ((Complex.continuous_ofReal.comp hcont).fourier_fourierInv_eq
      hf.ofReal hfourierint) ξ
  calc
    aux_fourierReal (squareRootGaussianDifference a ha j) ξ =
        FourierTransform.fourier
          (fun x : ℝ => (squareRootGaussianDifference a ha j x : ℂ)) ξ :=
      aux_fourierReal_eq_fourier _ _
    _ = (f ξ : ℂ) := hprofile
    _ = _ := rfl
end Auto
