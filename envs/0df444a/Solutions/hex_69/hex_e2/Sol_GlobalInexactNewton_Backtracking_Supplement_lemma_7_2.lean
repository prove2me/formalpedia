-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:16.397558+00:00
-- url     : https://prove2.me/submissions/a9c86ea6-9bdd-4c92-9f4b-40923fc8fc54

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F) (x : E)
    (ηbar : ℝ) (σ : ℝ → E) (hlevel : ηbar ∈ Set.Ico (0 : ℝ) 1)
    (hcurve : IsEqualityCurve F x ηbar σ) (hFx : F x ≠ 0)
    (hγ : 0 < curveAngle F x ηbar σ) (hinv : (fderiv ℝ F x).IsInvertible) :
    ∀ η ∈ Set.Icc (max ηbar (Real.sqrt (1 - (curveAngle F x ηbar σ) ^ 2))) 1,
      ‖σ η‖ ≤ (2 * ‖(fderiv ℝ F x).inverse‖ / curveAngle F x ηbar σ) *
        (1 - η) * ‖F x‖ := by
          obtain ⟨hσc, hσ1, hσeq⟩ := hcurve
          have hfpos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
          have hηbar0 : 0 ≤ ηbar := hlevel.1
          have hang : ∀ η ∈ Set.Ico ηbar 1, curveAngle F x ηbar σ ≤ residualAngle F x (σ η) := by
            intro η hη
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro _ ⟨t, -, rfl⟩
              unfold residualAngle
              positivity
            · exact ⟨η, hη, rfl⟩
          have hquad : ∀ η ∈ Set.Ico ηbar 1,
              2 * curveAngle F x ηbar σ * ‖F x‖ * ‖fderiv ℝ F x (σ η)‖
                ≤ ‖fderiv ℝ F x (σ η)‖ ^ 2 + (1 - η ^ 2) * ‖F x‖ ^ 2 := by
            intro η hη
            have heq := hσeq η (Set.Ico_subset_Icc_self hη)
            have hsq : ‖F x + fderiv ℝ F x (σ η)‖ ^ 2 = ‖F x‖ ^ 2
                + 2 * inner ℝ (F x) (fderiv ℝ F x (σ η)) + ‖fderiv ℝ F x (σ η)‖ ^ 2 :=
              norm_add_sq_real _ _
            rw [heq] at hsq
            have hη0 : 0 ≤ η := le_trans hηbar0 hη.1
            have hη2 : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
            by_cases hv : fderiv ℝ F x (σ η) = 0
            · rw [hv, norm_zero]; nlinarith
            · have hapos : 0 < ‖fderiv ℝ F x (σ η)‖ := norm_pos_iff.mpr hv
              have h1 := hang η hη
              unfold residualAngle at h1
              rw [le_div_iff₀ (by positivity)] at h1
              have hc : inner ℝ (F x) (fderiv ℝ F x (σ η)) ≤ 0 := by nlinarith
              rw [abs_of_nonpos hc] at h1
              nlinarith
          have hcont : ContinuousOn (fun η => ‖fderiv ℝ F x (σ η)‖) (Set.Icc ηbar 1) :=
            ((fderiv ℝ F x).continuous.comp_continuousOn hσc).norm
          have hstrict : ∀ η ∈ Set.Icc ηbar 1, Real.sqrt (1 - (curveAngle F x ηbar σ) ^ 2) < η →
              ‖fderiv ℝ F x (σ η)‖ < curveAngle F x ηbar σ * ‖F x‖ := by
            intro η hη hs
            by_contra hcon
            push Not at hcon
            have hsub : Set.Icc η 1 ⊆ Set.Icc ηbar 1 := Set.Icc_subset_Icc hη.1 le_rfl
            have hivt := intermediate_value_Icc' hη.2 (hcont.mono hsub)
            have hmem : curveAngle F x ηbar σ * ‖F x‖ ∈ Set.Icc
                ((fun η => ‖fderiv ℝ F x (σ η)‖) 1) ((fun η => ‖fderiv ℝ F x (σ η)‖) η) := by
              simp only [hσ1, map_zero, norm_zero]
              exact ⟨by positivity, hcon⟩
            obtain ⟨c, hc, hcv⟩ := hivt hmem
            simp only at hcv
            have hc1 : c ≠ 1 := by
              rintro rfl
              rw [hσ1, map_zero, norm_zero] at hcv
              have : 0 < curveAngle F x ηbar σ * ‖F x‖ := by positivity
              linarith
            have hcIco : c ∈ Set.Ico ηbar 1 := ⟨le_trans hη.1 hc.1, lt_of_le_of_ne hc.2 hc1⟩
            have hq := hquad c hcIco
            rw [hcv] at hq
            have hγ2 : curveAngle F x ηbar σ ^ 2 ≤ 1 - c ^ 2 := by
              have hf2 : 0 < ‖F x‖ ^ 2 := by positivity
              nlinarith
            have hcs : c ≤ Real.sqrt (1 - (curveAngle F x ηbar σ) ^ 2) :=
              le_trans (le_abs_self c) (Real.abs_le_sqrt (by linarith))
            linarith [hc.1]
          have hle : ∀ η ∈ Set.Icc (max ηbar (Real.sqrt (1 - (curveAngle F x ηbar σ) ^ 2))) 1,
              ‖fderiv ℝ F x (σ η)‖ ≤ curveAngle F x ηbar σ * ‖F x‖ := by
            intro η hη
            have hηI : η ∈ Set.Icc ηbar 1 := ⟨(le_max_left _ _).trans hη.1, hη.2⟩
            by_cases hη1 : η = 1
            · subst hη1; rw [hσ1, map_zero, norm_zero]; positivity
            have hηlt : η < 1 := lt_of_le_of_ne hη.2 hη1
            rcases ((le_max_right _ _).trans hη.1).lt_or_eq with h | h
            · exact (hstrict η hηI h).le
            · have := left_nhdsWithin_Ioo_neBot hηlt
              have hsub : Set.Ioo η 1 ⊆ Set.Icc ηbar 1 :=
                fun c hc => ⟨hηI.1.trans hc.1.le, hc.2.le⟩
              have ht : Tendsto (fun η => ‖fderiv ℝ F x (σ η)‖) (𝓝[Set.Ioo η 1] η)
                  (𝓝 ‖fderiv ℝ F x (σ η)‖) :=
                ((hcont η hηI).mono hsub).tendsto
              apply le_of_tendsto ht
              apply eventually_nhdsWithin_of_forall
              intro c hc
              exact (hstrict c (hsub hc) (h ▸ hc.1)).le
          intro η hη
          by_cases hη1 : η = 1
          · subst hη1; rw [hσ1]; simp
          have hηlt : η < 1 := lt_of_le_of_ne hη.2 hη1
          have hηI : η ∈ Set.Ico ηbar 1 := ⟨(le_max_left _ _).trans hη.1, hηlt⟩
          have hη0 : 0 ≤ η := le_trans hηbar0 hηI.1
          have hA := hle η hη
          have hq := hquad η hηI
          have hanorm : 0 ≤ ‖fderiv ℝ F x (σ η)‖ := norm_nonneg _
          have hbound1 : curveAngle F x ηbar σ * ‖F x‖ * ‖fderiv ℝ F x (σ η)‖
              ≤ (1 - η ^ 2) * ‖F x‖ ^ 2 := by nlinarith
          have hbound2 : curveAngle F x ηbar σ * ‖fderiv ℝ F x (σ η)‖ ≤ 2 * (1 - η) * ‖F x‖ := by
            have h3 : curveAngle F x ηbar σ * ‖fderiv ℝ F x (σ η)‖ ≤ (1 - η ^ 2) * ‖F x‖ := by
              have : ‖F x‖ * (curveAngle F x ηbar σ * ‖fderiv ℝ F x (σ η)‖)
                  ≤ ‖F x‖ * ((1 - η ^ 2) * ‖F x‖) := by nlinarith
              exact le_of_mul_le_mul_left this hfpos
            have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 hη.2) (sub_nonneg.2 hη.2)) hfpos.le
            nlinarith
          have hbound : ‖fderiv ℝ F x (σ η)‖ ≤ 2 * (1 - η) * ‖F x‖ / curveAngle F x ηbar σ := by
            rw [le_div_iff₀ hγ]; linarith
          have hση : ‖σ η‖ ≤ ‖(fderiv ℝ F x).inverse‖ * ‖fderiv ℝ F x (σ η)‖ := by
            calc ‖σ η‖ = ‖(fderiv ℝ F x).inverse (fderiv ℝ F x (σ η))‖ := by
                  rw [ContinuousLinearMap.IsInvertible.inverse_apply_self hinv]
              _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
          calc ‖σ η‖ ≤ ‖(fderiv ℝ F x).inverse‖ * ‖fderiv ℝ F x (σ η)‖ := hση
            _ ≤ ‖(fderiv ℝ F x).inverse‖ * (2 * (1 - η) * ‖F x‖ / curveAngle F x ηbar σ) :=
                mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
            _ = _ := by field_simp
