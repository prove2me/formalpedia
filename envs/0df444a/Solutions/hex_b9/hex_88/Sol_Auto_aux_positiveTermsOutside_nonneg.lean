-- Prove2me | solution 1 for Auto.aux_positiveTermsOutside_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:06.834996+00:00
-- url     : https://prove2.me/submissions/56a91ea1-de78-4da0-8a7a-ac0b7e385fff

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_01.hex_0f.Thm_Auto_aux_sk_gammaGaussian_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) : ∀ z, 0 ≤ aux_positiveTermsOutside γ i j z := by
  intro z
  unfold aux_positiveTermsOutside
  apply Finset.prod_nonneg
  intro r hr
  split_ifs <;> apply aux_sk_gammaGaussian_nonneg
end Auto
