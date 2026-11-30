-- Prove2me | solution 1 for Auto.aux_integral_twoDimensionalGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:06.639203+00:00
-- url     : https://prove2.me/submissions/0a9aec15-c85b-4a3e-931c-01c390b123fa

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_11.hex_4c.Thm_Auto_aux_integral_product_gaussianRescale
public import Theorems.hex_c5.hex_ea.Thm_Auto_aux_measurePreserving_WOne

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ) (u : Fin 2)
    (hq : ∀ r, 0 < q r) :
    (∫ v : RealPlane, twoDimensionalGaussian q u v) = 1 := by
  fin_cases u
  · simpa [twoDimensionalGaussian, W] using
      aux_integral_product_gaussianRescale q hq
  · let g : RealPlane → ℝ := fun v =>
      gaussianRescale (q 0) v.1 * gaussianRescale (q 1) v.2
    have hchange : (∫ v : RealPlane, g (aux_WOneContinuousLinearEquiv v)) =
        ∫ v : RealPlane, g v :=
      aux_measurePreserving_WOne.integral_comp
        aux_WOneContinuousLinearEquiv.toHomeomorph.measurableEmbedding g
    calc
      (∫ v : RealPlane, twoDimensionalGaussian q 1 v) =
          ∫ v : RealPlane, g (aux_WOneContinuousLinearEquiv v) := by
            congr
      _ = ∫ v : RealPlane, g v := hchange
      _ = 1 := aux_integral_product_gaussianRescale q hq
end Auto
