-- Prove2me | solution 1 for Auto.aux_fourierPlane_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:51.660176+00:00
-- url     : https://prove2.me/submissions/1d1f2ffa-faf0-4ad4-83a8-d566321c814e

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
theorem _root_.solution (f g : RealPlane → ℝ)
    (hf : Integrable f) (hg : Integrable g) (ξ : RealPlane) :
    aux_fourierPlane (fun v => f v - g v) ξ =
      aux_fourierPlane f ξ - aux_fourierPlane g ξ := by
  let e : RealPlane → ℂ := fun v => Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2)))
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ v, ‖e v‖ ≤ (1 : ℝ) := by
    intro v
    rw [show e v = Complex.exp
        ((↑(-2 * Real.pi * (v.1 * ξ.1 + v.2 * ξ.2)) : ℂ) * Complex.I) by
          dsimp [e]
          push_cast
          ring_nf,
      Complex.norm_exp]
    norm_num
  have hf' : Integrable (fun v : RealPlane => (f v : ℂ) * e v) := by
    apply (hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)).congr
    filter_upwards [] with v
    exact mul_comm _ _
  have hg' : Integrable (fun v : RealPlane => (g v : ℂ) * e v) := by
    apply (hg.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)).congr
    filter_upwards [] with v
    exact mul_comm _ _
  unfold aux_fourierPlane
  change (∫ v : RealPlane, ((f v - g v : ℝ) : ℂ) * e v) = _
  calc
    (∫ v : RealPlane, ((f v - g v : ℝ) : ℂ) * e v) =
        ∫ v : RealPlane, ((f v : ℂ) * e v - (g v : ℂ) * e v) := by
          apply integral_congr_ae
          filter_upwards [] with v
          push_cast
          ring
    _ = (∫ v : RealPlane, (f v : ℂ) * e v) -
        ∫ v : RealPlane, (g v : ℂ) * e v := integral_sub hf' hg'
    _ = _ := rfl
end Auto
