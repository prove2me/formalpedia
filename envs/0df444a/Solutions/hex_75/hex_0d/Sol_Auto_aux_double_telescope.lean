-- Prove2me | solution 1 for Auto.aux_double_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:15.710482+00:00
-- url     : https://prove2.me/submissions/230b152b-5cae-4b13-a427-d39ca2076a88

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_d1.hex_d7.Thm_Auto_aux_int_telescope
public import Theorems.hex_3b.hex_74.Thm_Auto_aux_fixed_telescope

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (J : ℕ)
    (y : RealVector γ.k × RealVector γ.k) :
    (∑ j ∈ Finset.range J,
      (∑ i, sandwichKernel γ (gaussianDifference γ) i (j : ℤ) y)) =
      aux_gammaBoundaryProduct γ (-1) y - aux_gammaBoundaryProduct γ ((J : ℤ) - 1) y := by
  simp_rw [aux_fixed_telescope]
  exact aux_int_telescope (fun j => aux_gammaBoundaryProduct γ j y) J
end Auto
