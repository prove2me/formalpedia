-- Prove2me | solution 1 for Auto.aux_integral_abs_gammaGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:49.222319+00:00
-- url     : https://prove2.me/submissions/20e523bb-da28-4ea7-ad89-8c8b4d178417

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_e7.hex_20.Thm_Auto_aux_integral_abs_twoDimensionalGaussian
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    (∫ v : RealPlane, |gammaGaussian γ i j v|) = 1 := by
  let q : Fin 2 → ℝ := fun r => γ.scales i r j
  have hq : ∀ r, 0 < q r := fun r =>
    aux_spacedSequence_pos (γ.scales_spaced i r) j
  simpa [gammaGaussian, q] using aux_integral_abs_twoDimensionalGaussian q
    (γ.orientation i) hq
end Auto
