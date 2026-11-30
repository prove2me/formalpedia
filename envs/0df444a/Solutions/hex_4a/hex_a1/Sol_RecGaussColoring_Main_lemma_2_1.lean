-- Prove2me | solution 1 for RecGaussColoring.Main.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:02:25.191321+00:00
-- url     : https://prove2.me/submissions/c2fd7f39-e4db-4d1d-b19b-0cdc7a910631

import Definitions.hex_ef.hex_7a.Def_RecGaussColoring_Main_Gaussian

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LA

open Cohen2019.Robust

/-- The law of `⟪g, w⟫` under the standard Gaussian is `N(0,1)` for a unit vector `w`. -/
theorem map_inner_unit {d : ℕ} (w : Space d) (hw : ‖w‖ = 1) :
    (stdGaussian (Space d)).map (fun g => ⟪g, w⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Space d)) ((innerSL ℝ w))
  have hf : (⇑(innerSL ℝ w) : Space d → ℝ) = fun g => ⟪g, w⟫ := by
    funext g; simp [innerSL_apply_apply, real_inner_comm]
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hw, hf] at h
  rw [h]
  simp

theorem prob_inner_gt {d : ℕ} (w : Space d) (hw : ‖w‖ = 1) (ε : ℝ) :
    gaussProb {g : Space d | ε < ⟪g, w⟫} = PhiTail ε := by
  unfold gaussProb PhiTail Phi
  have hm : Measurable (fun g : Space d => ⟪g, w⟫) := by fun_prop
  have : {g : Space d | ε < ⟪g, w⟫} = (fun g => ⟪g, w⟫) ⁻¹' Set.Ioi ε := rfl
  rw [this, ← map_measureReal_apply hm measurableSet_Ioi, map_inner_unit w hw,
    ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

end RecGaussColoring.Main.LA

open RecGaussColoring.Main RecGaussColoring.Main.LA in
theorem solution (d : ℕ) (X : Finset (Space d)) (s δ : ℝ)
    (hcover : IsCover X s δ) (hnorm : ∀ x ∈ X, ‖x‖ ≤ 1)
    (z : Space d) (hz : ‖z‖ = 1) (ε : ℝ) (hε : 0 ≤ ε) :
  IsCover (X.image (projectOff z)) (s-ε) (δ-2*PhiTail ε) := by
  unfold IsCover at *
  set E1 := {g : Space d | ∃ x ∈ X, s ≤ ⟪g, x⟫}
  set E2 := {g : Space d | |⟪g, z⟫| ≤ ε}
  set T := {g : Space d | ∃ x ∈ X.image (projectOff z), s - ε ≤ ⟪g, x⟫}
  have hsub : E1 ∩ E2 ⊆ T := by
    rintro g ⟨⟨x, hx, hsx⟩, hg⟩
    refine ⟨projectOff z x, Finset.mem_image_of_mem _ hx, ?_⟩
    have hxz : |⟪x, z⟫| ≤ 1 := by
      calc |⟪x, z⟫| ≤ ‖x‖ * ‖z‖ := abs_real_inner_le_norm x z
        _ ≤ 1 := by rw [hz, mul_one]; exact hnorm x hx
    have hprod : |⟪x, z⟫ * ⟪g, z⟫| ≤ ε := by
      rw [abs_mul]
      calc |⟪x, z⟫| * |⟪g, z⟫| ≤ 1 * ε :=
            mul_le_mul hxz hg (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have hval : ⟪g, projectOff z x⟫ = ⟪g, x⟫ - ⟪x, z⟫ * ⟪g, z⟫ := by
      unfold projectOff
      rw [inner_sub_right, real_inner_smul_right]
    rw [hval]
    linarith [(abs_le.1 hprod).2]
  have hcomp : E2ᶜ ⊆ {g : Space d | ε < ⟪g, z⟫} ∪ {g : Space d | ε < ⟪g, -z⟫} := by
    intro g hg
    simp only [E2, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hg
    rcases lt_abs.1 hg with h | h
    · exact Or.inl h
    · right; show ε < ⟪g, -z⟫; rw [inner_neg_right]; exact h
  have hE2c : gaussProb E2ᶜ ≤ 2 * PhiTail ε := by
    have h1 := prob_inner_gt z hz ε
    have h2 := prob_inner_gt (-z) (by rw [norm_neg, hz]) ε
    unfold gaussProb at *
    calc (stdGaussian (Space d)).real E2ᶜ
        ≤ (stdGaussian (Space d)).real
            ({g : Space d | ε < ⟪g, z⟫} ∪ {g : Space d | ε < ⟪g, -z⟫}) := measureReal_mono hcomp
      _ ≤ _ := measureReal_union_le _ _
      _ = 2 * PhiTail ε := by rw [h1, h2]; ring
  have hE1 : gaussProb E1 ≤ gaussProb (E1 ∩ E2) + gaussProb E2ᶜ := by
    unfold gaussProb
    calc (stdGaussian (Space d)).real E1 ≤ (stdGaussian (Space d)).real ((E1 ∩ E2) ∪ E2ᶜ) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro g hg
          by_cases h : g ∈ E2
          · exact Or.inl ⟨hg, h⟩
          · exact Or.inr h
      _ ≤ _ := measureReal_union_le _ _
  have hT : gaussProb (E1 ∩ E2) ≤ gaussProb T := by
    unfold gaussProb; exact measureReal_mono hsub
  linarith
