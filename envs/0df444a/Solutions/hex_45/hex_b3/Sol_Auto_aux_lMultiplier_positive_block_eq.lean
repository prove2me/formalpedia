-- Prove2me | solution 1 for Auto.aux_lMultiplier_positive_block_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:52:24.559256+00:00
-- url     : https://prove2.me/submissions/9bb06e86-cc27-40f1-a13a-d00f2a0499db

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ff.hex_90.Thm_Auto_aux_lMultiplier_positive_eq
public import Theorems.hex_b8.hex_8b.Thm_Auto_aux_sum_Ico_int_telescope

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    ∑ x ∈ aux_lMultiplierPosIndices N, aux_lMultiplierTerm γ i j x =
      lMultiplierAtScale γ (γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j -
      lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j := by
  classical
  let F : ℤ → RealPlane → ℝ := fun h =>
    lMultiplierAtScale γ ((2 : ℝ) ^ (h - 1) *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j
  calc
    ∑ x ∈ aux_lMultiplierPosIndices N, aux_lMultiplierTerm γ i j x =
        ∑ h ∈ Finset.Icc 1 (N : ℤ), aux_lMultiplierTerm γ i j (h, 0) := by
      unfold aux_lMultiplierPosIndices
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact congrArg Prod.fst hab
    _ = ∑ h ∈ Finset.Icc 1 (N : ℤ), (F h - F (h + 1)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hpos : 0 < h := by
        exact lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hh).1
      have hmem : (h, 0) ∈ multiplierIndexSet γ := by
        change (h ≠ 0 ∧ 0 = 0) ∨ (h = 0 ∧ (0 : ℤ).natAbs ≤ geometricDelta γ)
        exact Or.inl ⟨by omega, rfl⟩
      simp only [aux_lMultiplierTerm, hmem, ↓reduceDIte]
      convert aux_lMultiplier_positive_eq γ ⟨(h, 0), hmem⟩ i j
        (by change h ≠ 0; omega) hpos using 1; simp [F]
    _ = ∑ h ∈ Finset.Ico 1 ((N : ℤ) + 1), (F h - F (h + 1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc 1 (N : ℤ)]
    _ = F 1 - F (1 + (N : ℤ)) := by
      convert aux_sum_Ico_int_telescope F 1 N using 1; ring_nf
    _ = _ := by
      simp [F]
end Auto
