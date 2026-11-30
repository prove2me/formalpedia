-- Prove2me | solution 1 for Auto.aux_fourierReal_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:14.740706+00:00
-- url     : https://prove2.me/submissions/5548fb22-59b4-4c55-8328-6cca95772140

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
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
    aux_fourierReal (fun x => f x - g x) u =
      aux_fourierReal f u - aux_fourierReal g u := by
  let e : ℝ → ℂ := fun x => Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * x * u))
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ x, ‖e x‖ ≤ (1 : ℝ) := by
    intro x
    rw [show e x = Complex.exp
        (((-2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I) by
          dsimp [e]
          push_cast
          ring_nf,
      Complex.norm_exp]
    norm_num
  have hfint := Auto.aux_memW0_integrable_of_addHaar hf
  have hgint := Auto.aux_memW0_integrable_of_addHaar hg
  have hf' : Integrable (fun x : ℝ => (f x : ℂ) * e x) := by
    apply (hfint.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)).congr
    filter_upwards [] with x
    exact mul_comm _ _
  have hg' : Integrable (fun x : ℝ => (g x : ℂ) * e x) := by
    apply (hgint.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)).congr
    filter_upwards [] with x
    exact mul_comm _ _
  unfold aux_fourierReal
  change (∫ x : ℝ, ((f x - g x : ℝ) : ℂ) * e x) = _
  calc
    (∫ x : ℝ, ((f x - g x : ℝ) : ℂ) * e x) =
        ∫ x : ℝ, ((f x : ℂ) * e x - (g x : ℂ) * e x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          push_cast
          ring
    _ = (∫ x : ℝ, (f x : ℂ) * e x) - ∫ x : ℝ, (g x : ℂ) * e x :=
      integral_sub hf' hg'
    _ = _ := by rfl
end Auto
