-- Prove2me | solution 1 for Auto.aux_fourier_re_fourierInv_of_real_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:42:00.379948+00:00
-- url     : https://prove2.me/submissions/78a4fcbb-c050-445f-b491-573dbe9f72ee

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_31.hex_69.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_real_of_even


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution
    (f : ℝ → ℂ) (hcont : Continuous f) (hint : Integrable f)
    (hinvint : Integrable (FourierTransformInv.fourierInv f))
    (hreal : ∀ xi : ℝ, ∃ r : ℝ, f xi = r)
    (heven : ∀ xi : ℝ, f (-xi) = f xi) (xi : ℝ) :
    FourierTransform.fourier
      (fun q => ((FourierTransformInv.fourierInv f q).re : ℂ)) xi = f xi := by
  let g : ℝ → ℝ := fun q => (f q).re
  have hfg : f = fun q => (g q : ℂ) := by
    funext q
    rcases hreal q with ⟨r, hr⟩
    calc
      f q = (r : ℂ) := hr
      _ = ((f q).re : ℂ) := by
        congr 1
        rw [hr]
        simp
      _ = (g q : ℂ) := by rfl
  have hgint : Integrable g := by
    change Integrable (fun q => RCLike.re (f q))
    exact hint.re
  have hgeven : ∀ q : ℝ, g (-q) = g q := fun q =>
    congrArg Complex.re (heven q)
  have him (q : ℝ) : (FourierTransformInv.fourierInv f q).im = 0 := by
    rw [hfg]
    exact aux_diagonalSquareRoot_inverseFourier_real_of_even g hgint hgeven q
  have hinvreal : FourierTransformInv.fourierInv f =
      fun q => ((FourierTransformInv.fourierInv f q).re : ℂ) := by
    funext q
    apply Complex.ext <;> simp [him q]
  have hinv_eq_fourier : FourierTransformInv.fourierInv f =
      FourierTransform.fourier f := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    funext q
    apply Real.fourier_congr_ae
    filter_upwards [] with x
    exact heven x
  have hfourierint : Integrable (FourierTransform.fourier f) := by
    rw [← hinv_eq_fourier]
    exact hinvint
  rw [← hinvreal]
  exact congrFun (hcont.fourier_fourierInv_eq hint hfourierint) xi
end Auto
