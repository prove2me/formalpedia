-- Prove2me | solution 1 for Auto.aux_fourierPlane_twoDimensionalGaussian_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:51.60522+00:00
-- url     : https://prove2.me/submissions/d67b652f-8544-443e-b31e-75259d8057b2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor
public import Theorems.hex_89.hex_0d.Thm_Auto_aux_fourierReal_gaussianRescale
public import Theorems.hex_c5.hex_ea.Thm_Auto_aux_measurePreserving_WOne


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) (ξ η : ℝ) :
    aux_fourierPlane (twoDimensionalGaussian q 1) (ξ, η) =
      (Auto.gaussian (q 0 * ((ξ + η) / Real.sqrt 2)) *
        Auto.gaussian (q 1 * ((-ξ + η) / Real.sqrt 2)) : ℂ) := by
  let g : RealPlane → ℝ := fun w =>
    gaussianRescale (q 0) w.1 * gaussianRescale (q 1) w.2
  let F : RealPlane → ℂ := fun w => (g w : ℂ) * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I *
      ((aux_WOneContinuousLinearEquiv.symm w).1 * ξ +
        (aux_WOneContinuousLinearEquiv.symm w).2 * η)))
  have hchange : (∫ v : RealPlane, F (aux_WOneContinuousLinearEquiv v)) =
      ∫ w : RealPlane, F w :=
    aux_measurePreserving_WOne.integral_comp
      aux_WOneContinuousLinearEquiv.toHomeomorph.measurableEmbedding F
  have hinv_apply (w : RealPlane) : aux_WOneContinuousLinearEquiv.symm w =
      ((w.1 - w.2) / Real.sqrt 2, (w.1 + w.2) / Real.sqrt 2) := by
    rfl
  calc
    aux_fourierPlane (twoDimensionalGaussian q 1) (ξ, η) =
        ∫ v : RealPlane, F (aux_WOneContinuousLinearEquiv v) := by
          unfold aux_fourierPlane
          apply integral_congr_ae
          filter_upwards [] with v
          dsimp [F]
          rw [aux_WOneContinuousLinearEquiv.symm_apply_apply]
          simp only [g]
          rw [show twoDimensionalGaussian q 1 v =
              g (aux_WOneContinuousLinearEquiv v) by
                simp [g, twoDimensionalGaussian, W, aux_WOneContinuousLinearEquiv]]
    _ = ∫ w : RealPlane, F w := hchange
    _ = aux_fourierPlane
        (fun w : RealPlane => gaussianRescale (q 0) w.1 * gaussianRescale (q 1) w.2)
        ((ξ + η) / Real.sqrt 2, (-ξ + η) / Real.sqrt 2) := by
          unfold aux_fourierPlane
          apply integral_congr_ae
          filter_upwards [] with w
          dsimp only [F, g]
          rw [hinv_apply w]
          congr 1
          congr 1
          push_cast
          ring
    _ = _ := by
      rw [aux_fourierPlane_tensor,
        aux_fourierReal_gaussianRescale (q 0) (hq 0) ((ξ + η) / Real.sqrt 2),
        aux_fourierReal_gaussianRescale (q 1) (hq 1) ((-ξ + η) / Real.sqrt 2)]
end Auto
