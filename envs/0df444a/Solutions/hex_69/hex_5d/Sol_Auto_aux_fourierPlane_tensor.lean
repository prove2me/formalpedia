-- Prove2me | solution 1 for Auto.aux_fourierPlane_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:04.974229+00:00
-- url     : https://prove2.me/submissions/1b411388-c91d-42bf-ab39-37a709d49dd2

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
theorem _root_.solution (f g : ℝ → ℝ) (ξ η : ℝ) :
    aux_fourierPlane (fun v : RealPlane => f v.1 * g v.2) (ξ, η) =
      aux_fourierReal f ξ * aux_fourierReal g η := by
  unfold aux_fourierPlane aux_fourierReal
  rw [Measure.volume_eq_prod]
  let F : ℝ → ℂ := fun x => (f x : ℂ) *
    Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * x * ξ))
  let G : ℝ → ℂ := fun y => (g y : ℂ) *
    Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * y * η))
  calc
    (∫ v : ℝ × ℝ, ((f v.1 * g v.2 : ℝ) : ℂ) *
        Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ + v.2 * η)))) =
        ∫ v : ℝ × ℝ, F v.1 * G v.2 := by
          apply integral_congr_ae
          filter_upwards [] with v
          dsimp [F, G]
          push_cast
          calc
            ↑(f v.1) * ↑(g v.2) *
                Complex.exp (-(2 * ↑Real.pi * Complex.I *
                  (↑v.1 * ↑ξ + ↑v.2 * ↑η))) =
                (↑(f v.1) * ↑(g v.2)) *
                  (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑v.1 * ↑ξ)) *
                    Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑v.2 * ↑η))) := by
                  rw [← Complex.exp_add]
                  congr 1
                  ring_nf
            _ = ↑(f v.1) * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑v.1 * ↑ξ)) *
                (↑(g v.2) * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑v.2 * ↑η))) := by
                  ring
    _ = (∫ x, F x) * ∫ y, G y := integral_prod_mul F G
    _ = aux_fourierReal f ξ * aux_fourierReal g η := by rfl
end Auto
