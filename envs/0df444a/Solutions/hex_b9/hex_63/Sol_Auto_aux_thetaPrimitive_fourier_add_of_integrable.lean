-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_fourier_add_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:28.41502+00:00
-- url     : https://prove2.me/submissions/e746b8cf-e6c8-4b64-9579-fb6d9cd92ec7

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℂ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => f x + g x) xi =
      FourierTransform.fourier f xi + FourierTransform.fourier g xi := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let e : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ x, ‖e x‖ ≤ (1 : ℝ) := by
    intro x
    rw [show e x = Complex.exp (((-2 * Real.pi * x * xi : ℝ) : ℂ) * Complex.I) by
      rfl, Complex.norm_exp]
    norm_num
  have hfi : Integrable (fun x : ℝ => e x • f x) :=
    hf.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  have hgi : Integrable (fun x : ℝ => e x • g x) :=
    hg.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  rw [← integral_add hfi hgi]
  apply integral_congr_ae
  filter_upwards [] with x
  change e x • (f x + g x) = e x • f x + e x • g x
  rw [smul_add]
end Auto
