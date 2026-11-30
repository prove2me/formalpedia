-- Prove2me | solution 1 for Auto.aux_realInverseFourier_eq_cosineIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:13:18.438046+00:00
-- url     : https://prove2.me/submissions/fd4ef1b2-0577-489e-8354-238af51b4709

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    (FourierTransformInv.fourierInv (fun ξ : ℝ => (f ξ : ℂ)) x).re =
      ∫ ξ : ℝ, f ξ * Real.cos (2 * Real.pi * x * ξ) := by
  let e : ℝ → ℂ := fun ξ =>
    Complex.exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ ξ : ℝ, ‖e ξ‖ ≤ (1 : ℝ) := by
    intro ξ
    rw [show e ξ = Complex.exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * Complex.I) by rfl,
      Complex.norm_exp]
    norm_num
  have h_integrable : Integrable (fun ξ : ℝ => e ξ * (f ξ : ℂ)) :=
    hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  have h_integrable' : Integrable (fun ξ : ℝ =>
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) * (f ξ : ℂ)) := by
    simpa [e, Real.inner_apply, mul_assoc, mul_left_comm, mul_comm] using h_integrable
  rw [Real.fourierInv_eq']
  change (∫ ξ : ℝ,
    Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) * (f ξ : ℂ)).re = _
  calc
    (∫ ξ : ℝ,
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) * (f ξ : ℂ)).re =
        ∫ ξ : ℝ,
          (Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) *
            (f ξ : ℂ)).re :=
      (integral_re h_integrable').symm
    _ = ∫ ξ : ℝ, f ξ * Real.cos (2 * Real.pi * x * ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [Complex.exp_ofReal_mul_I_re]
      rw [Real.inner_apply]
      ring_nf
end Auto
