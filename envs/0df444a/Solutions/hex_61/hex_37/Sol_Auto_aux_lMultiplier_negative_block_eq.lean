-- Prove2me | solution 1 for Auto.aux_lMultiplier_negative_block_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:52:17.623872+00:00
-- url     : https://prove2.me/submissions/3cfc1c91-9405-4fc5-8a17-fcf60dd3fa3a

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_fe.hex_11.Thm_Auto_aux_lMultiplier_negative_eq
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
    (i : Fin γ.k) (j : ℤ)
    (N : ℕ) :
    ∑ x ∈ aux_lMultiplierNegIndices N, aux_lMultiplierTerm γ i j x =
      lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
      lMultiplierAtScale γ (γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j := by
  classical
  let F : ℤ → RealPlane → ℝ := fun h =>
    lMultiplierAtScale γ ((2 : ℝ) ^ h *
      γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j
  calc
    ∑ x ∈ aux_lMultiplierNegIndices N, aux_lMultiplierTerm γ i j x =
        ∑ h ∈ Finset.Icc (-(N : ℤ)) (-1), aux_lMultiplierTerm γ i j (h, 0) := by
      unfold aux_lMultiplierNegIndices
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact congrArg Prod.fst hab
    _ = ∑ h ∈ Finset.Icc (-(N : ℤ)) (-1), (F h - F (h + 1)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hneg : h < 0 := by
        simp only [Finset.mem_Icc] at hh
        omega
      have hmem : (h, 0) ∈ multiplierIndexSet γ := by
        simp [multiplierIndexSet, hneg.ne]
      simp [aux_lMultiplierTerm, hmem]
      simpa [F] using aux_lMultiplier_negative_eq γ ⟨(h, 0), hmem⟩ i j
        (by change h ≠ 0; omega) hneg
    _ = ∑ h ∈ Finset.Ico (-(N : ℤ)) 0, (F h - F (h + 1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc (-(N : ℤ)) (-1)]
      norm_num
    _ = F (-(N : ℤ)) - F ((-(N : ℤ)) + (N : ℤ)) := by
      simpa using aux_sum_Ico_int_telescope F (-(N : ℤ)) N
    _ = F (-(N : ℤ)) - F 0 := by congr 2; omega
    _ = _ := by simp [F]
end Auto
