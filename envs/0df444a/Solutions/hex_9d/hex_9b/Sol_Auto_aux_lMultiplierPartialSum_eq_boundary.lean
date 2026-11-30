-- Prove2me | solution 1 for Auto.aux_lMultiplierPartialSum_eq_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:22.868653+00:00
-- url     : https://prove2.me/submissions/8c0fc0b1-9edc-4d74-86c3-1bdfba298bdb

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_cd.hex_1a.Thm_Auto_aux_lMultiplier_truncation_decomp
public import Theorems.hex_61.hex_37.Thm_Auto_aux_lMultiplier_negative_block_eq
public import Theorems.hex_18.hex_de.Thm_Auto_aux_lMultiplier_vertical_block_eq
public import Theorems.hex_45.hex_b3.Thm_Auto_aux_lMultiplier_positive_block_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) (hN : geometricDelta γ < N) :
    lMultiplierPartialSum γ i j N =
      lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
      lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j := by
  classical
  have hnv : Disjoint (aux_lMultiplierNegIndices N)
      (aux_lMultiplierVerticalIndices (geometricDelta γ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hneg hvert
    simp [aux_lMultiplierNegIndices, aux_lMultiplierVerticalIndices] at hneg hvert
    omega
  have hnvpos : Disjoint
      (aux_lMultiplierNegIndices N ∪ aux_lMultiplierVerticalIndices (geometricDelta γ))
      (aux_lMultiplierPosIndices N) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hleft hpos
    simp only [aux_lMultiplierNegIndices, Int.reduceNeg, aux_lMultiplierVerticalIndices,
      Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, ↓existsAndEq,
      true_and, exists_eq_right_right, aux_lMultiplierPosIndices] at hleft hpos
    rcases hleft with hneg | hvert <;> omega
  unfold lMultiplierPartialSum
  rw [aux_lMultiplier_truncation_decomp γ N hN]
  rw [Finset.sum_union hnvpos, Finset.sum_union hnv]
  rw [aux_lMultiplier_negative_block_eq, aux_lMultiplier_vertical_block_eq,
    aux_lMultiplier_positive_block_eq]
  abel
end Auto
