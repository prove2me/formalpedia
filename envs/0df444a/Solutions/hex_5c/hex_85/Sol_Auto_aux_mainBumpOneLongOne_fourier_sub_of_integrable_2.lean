-- Prove2me | solution 2 for Auto.aux_mainBumpOneLongOne_fourier_sub_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:51.224152+00:00
-- url     : https://prove2.me/submissions/1d3c3d91-a113-4c65-86dd-ce4d6cc6b467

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
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (g x : ℂ)) xi := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ x, ‖e x‖ ≤ (1 : ℝ) := by
    intro x
    rw [show e x = Complex.exp (((-2 * Real.pi * x * xi : ℝ) : ℂ) * Complex.I) by rfl,
      Complex.norm_exp]
    norm_num
  have hf' : Integrable (fun x : ℝ ↦ e x * (f x : ℂ)) :=
    hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  have hg' : Integrable (fun x : ℝ ↦ e x * (g x : ℂ)) :=
    hg.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) = _
  calc
    (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) =
      ∫ x : ℝ, (e x * (f x : ℂ) - e x * (g x : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        push_cast
        ring
    _ = (∫ x : ℝ, e x * (f x : ℂ)) - ∫ x : ℝ, e x * (g x : ℂ) :=
      integral_sub hf' hg'
    _ = _ := by rfl
end Auto
