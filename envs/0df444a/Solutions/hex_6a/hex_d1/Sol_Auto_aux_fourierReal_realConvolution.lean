-- Prove2me | solution 1 for Auto.aux_fourierReal_realConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:42:31.113065+00:00
-- url     : https://prove2.me/submissions/4a82b791-488d-49a2-bd61-34e30cf23e0f

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g) (u : ℝ) :
    aux_fourierReal (realConvolution f g) u =
      aux_fourierReal f u * aux_fourierReal g u := by
  have hfint : Integrable (fun x : ℝ => (f x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hf).ofReal
  have hgint : Integrable (fun x : ℝ => (g x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hg).ofReal
  have hcomplex : (fun x : ℝ => (realConvolution f g x : ℂ)) =
      (fun x : ℝ => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ => (g x : ℂ)) := by
    funext x
    rw [convolution_eq_swap]
    unfold realConvolution
    calc
      ((∫ q : ℝ, f (x - q) * g q : ℝ) : ℂ) =
          ∫ q : ℝ, ((f (x - q) * g q : ℝ) : ℂ) :=
        (integral_ofReal (μ := volume) (𝕜 := ℂ)
          (f := fun q : ℝ => f (x - q) * g q)).symm
      _ = ∫ q : ℝ, (f (x - q) : ℂ) * (g q : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [Complex.ofReal_mul]
  rw [aux_fourierReal_eq_fourier, hcomplex,
    Real.fourier_mul_convolution_eq hfint hgint,
    ← aux_fourierReal_eq_fourier f,
    ← aux_fourierReal_eq_fourier g]
end Auto
