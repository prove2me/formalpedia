-- Prove2me | solution 1 for Besicovitch.Example.exists_lipschitzOnWith_of_hausdorffMeasure_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:06.692364+00:00
-- url     : https://prove2.me/submissions/cd0f2ed8-d770-440f-98c9-b079704f2d76

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_d4.hex_84.Thm_Besicovitch_Example_lipschitzWith_curve_coord
public import Theorems.hex_b4.hex_f8.Thm_Besicovitch_Example_image_subset_graphMap_image
public import Theorems.hex_b9.hex_b3.Thm_Besicovitch_Example_hausdorffMeasure_image_eq_zero_of_volume_eq_zero
public import Theorems.hex_8b.hex_82.Thm_Besicovitch_Example_volume_image_eq_zero_of_fderiv_eq_zero
public import Theorems.hex_d8.hex_c0.Thm_Besicovitch_Example_exists_lipschitzOnWith_of_piece
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_f2.hex_f1.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_eq_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {K : ℝ≥0} {f : ℝ → Plane}
    (hf : LipschitzWith K f) (hpos : 0 < μH[1] (range f ∩ besicovitchSet)) :
    ∃ (L : ℝ≥0) (A : Set ℝ), A ⊆ Icc 0 1 ∧ 0 < volume A ∧
      LipschitzOnWith L besicovitchFun A := by
  classical
  rw [← image_preimage_eq_range_inter] at hpos
  set B := f ⁻¹' besicovitchSet
  set f₁ : ℝ → ℝ := fun t ↦ f t 0
  have hf₁lip : LipschitzWith K f₁ := lipschitzWith_curve_coord hf 0
  set D := {t | DifferentiableAt ℝ f₁ t}
  have hDc : volume {t | ¬ DifferentiableAt ℝ f₁ t} = 0 :=
    ae_iff.mp (hf₁lip.ae_differentiableAt (μ := volume))
  set B₀ := B ∩ D ∩ {t | fderiv ℝ f₁ t = 0}
  set B₁ := B ∩ D ∩ {t | fderiv ℝ f₁ t ≠ 0}
  -- the curve over the non-differentiability points is null
  have h1 : μH[1] (f '' (B \ D)) = 0 :=
    hausdorffMeasure_image_eq_zero_of_volume_eq_zero hf
      (measure_mono_null (fun t ht ↦ ht.2) hDc)
  -- the curve over the zero-derivative points is null
  have h2 : μH[1] (f '' B₀) = 0 := by
    refine measure_mono_null (image_subset_graphMap_image fun t ht ↦ ht.1.1)
      (hausdorffMeasure_graphMap_image_eq_zero ?_)
    exact volume_image_eq_zero_of_fderiv_eq_zero fun t ht ↦ ⟨ht.1.2, ht.2⟩
  -- so the curve over the nonzero-derivative points has positive measure
  have hcover : B ⊆ (B \ D) ∪ B₀ ∪ B₁ := by
    intro t ht
    by_cases hDt : t ∈ D
    · by_cases h0 : fderiv ℝ f₁ t = 0
      · exact Or.inl (Or.inr ⟨⟨ht, hDt⟩, h0⟩)
      · exact Or.inr ⟨⟨ht, hDt⟩, h0⟩
    · exact Or.inl (Or.inl ⟨ht, hDt⟩)
  have hpos' : 0 < μH[1] (f '' B₁) := by
    by_contra h
    rw [not_lt, nonpos_iff_eq_zero] at h
    have hle : μH[1] (f '' B) ≤
        μH[1] (f '' (B \ D)) + μH[1] (f '' B₀) + μH[1] (f '' B₁) :=
      calc μH[1] (f '' B) ≤ μH[1] (f '' ((B \ D) ∪ B₀ ∪ B₁)) :=
            measure_mono (image_mono hcover)
        _ = μH[1] (f '' (B \ D) ∪ f '' B₀ ∪ f '' B₁) := by rw [image_union, image_union]
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    rw [h1, h2, h, add_zero, add_zero] at hle
    exact absurd (hpos.trans_le hle) (lt_irrefl _)
  -- partition the nonzero-derivative points into pieces with good linear approximations
  have hderiv : ∀ t ∈ B₁, HasFDerivWithinAt f₁ (fderiv ℝ f₁ t) B₁ t :=
    fun t ht ↦ ht.1.2.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, -, -, hcov, happrox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f₁ B₁
      (fun t ↦ fderiv ℝ f₁ t) hderiv (fun A ↦ if A = 0 then 1 else ‖A‖₊ / 2)
      fun A ↦ by
        split_ifs with h
        · exact one_ne_zero
        · exact div_ne_zero (nnnorm_ne_zero_iff.mpr h) two_ne_zero
  -- some piece carries positive measure
  obtain ⟨n, hn⟩ : ∃ n, 0 < μH[1] (f '' (B₁ ∩ t n)) := by
    by_contra h
    have hsum : ∑' n, μH[1] (f '' (B₁ ∩ t n)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun n ↦
        nonpos_iff_eq_zero.mp (not_lt.mp (not_exists.mp h n))
    have hle : μH[1] (f '' B₁) ≤ ∑' n, μH[1] (f '' (B₁ ∩ t n)) :=
      calc μH[1] (f '' B₁) ≤ μH[1] (f '' ⋃ n, B₁ ∩ t n) := by
            refine measure_mono (image_mono ?_)
            rw [← inter_iUnion]
            exact subset_inter subset_rfl hcov
        _ = μH[1] (⋃ n, f '' (B₁ ∩ t n)) := by rw [image_iUnion]
        _ ≤ _ := measure_iUnion_le _
    rw [hsum] at hle
    exact absurd (hpos'.trans_le hle) (lt_irrefl _)
  -- the linear map of that piece is nonzero
  have hne : B₁.Nonempty :=
    (Set.image_nonempty.mp (nonempty_of_measure_ne_zero hn.ne')).mono inter_subset_left
  obtain ⟨y, hy, hAy⟩ := hA hne n
  have hAne : A n ≠ 0 := by rw [hAy]; exact hy.2
  have happ := happrox n
  simp only [hAne, ↓reduceIte] at happ
  exact exists_lipschitzOnWith_of_piece hf (fun s hs ↦ hs.1.1.1) hAne happ hn
end Besicovitch.Example
