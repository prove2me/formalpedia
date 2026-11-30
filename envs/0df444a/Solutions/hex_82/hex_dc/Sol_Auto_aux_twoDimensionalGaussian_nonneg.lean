-- Prove2me | solution 1 for Auto.aux_twoDimensionalGaussian_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:42.787603+00:00
-- url     : https://prove2.me/submissions/efab21cc-43b4-4b9f-bb1a-6282aa4f0223

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_2e.hex_31.Thm_Auto_aux_gaussianRescale_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ) (u : Fin 2)
    (hq : ∀ r, 0 < q r) (v : RealPlane) :
    0 ≤ twoDimensionalGaussian q u v := by
  unfold twoDimensionalGaussian
  exact mul_nonneg (aux_gaussianRescale_pos (hq 0)).le
    (aux_gaussianRescale_pos (hq 1)).le
end Auto
