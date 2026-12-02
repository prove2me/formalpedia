-- Prove2me | solution 1 for DeGiorgi.smoothCompactSupport_L2_bound_on_bounded_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:43:55.031559+00:00
-- url     : https://prove2.me/submissions/e2fb0025-01b6-4cdf-8560-7a627d5d8cc8

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_9f.hex_f8.Thm_DeGiorgi_norm_fderiv_eq_smoothGradNorm
import Theorems.hex_ed.hex_07.Thm_DeGiorgi_support_smoothGradNorm_subset_tsupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hd : 2 ≤ d) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        eLpNorm u 2 (volume.restrict Ω) ≤
          C * eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω) := by
  obtain ⟨R, hR_pos, hΩ_sub⟩ := hΩ_bdd.subset_closedBall_lt (0 : ℝ) (0 : E)
  let s : Set E := Metric.closedBall (0 : E) R
  have hs_bdd : Bornology.IsBounded s := Metric.isBounded_closedBall
  have hs_finite : volume s < ∞ := measure_closedBall_lt_top
  by_cases hd_eq_two : d = 2
  · let Csob : ℝ≥0 := MeasureTheory.eLpNormLESNormFDerivOfLeConst ℝ volume s 1 2
    let C : ℝ≥0∞ := (Csob : ℝ≥0∞) * (volume s) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top <|
        ENNReal.rpow_lt_top_of_nonneg (by positivity) hs_finite.ne
    · intro u hu hu_cpt hu_sub
      have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
      have hu_support_sub : Function.support u ⊆ Ω := subset_closure.trans hu_sub
      have hu_support_sub_s : Function.support u ⊆ s := hu_support_sub.trans hΩ_sub
      have hgrad_support_sub : Function.support (smoothGradNorm u) ⊆ Ω :=
        support_smoothGradNorm_subset_tsupport.trans hu_sub
      have hgrad_support_sub_s : Function.support (smoothGradNorm u) ⊆ s :=
        hgrad_support_sub.trans hΩ_sub
      have hgrad_cont : Continuous (smoothGradNorm u) := by
        have hcont_fderiv : Continuous (fderiv ℝ u) :=
          hu.continuous_fderiv (by simp)
        have hsmooth_eq : smoothGradNorm u = fun x => ‖fderiv ℝ u x‖ := by
          ext x
          exact (norm_fderiv_eq_smoothGradNorm (u := u) (x := x)).symm
        rw [hsmooth_eq]
        exact continuous_norm.comp hcont_fderiv
      have hu_eq_full :
          eLpNorm u 2 (volume.restrict Ω) = eLpNorm u 2 volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hu_support_sub]
      have hgrad_eq_full :
          eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω) =
            eLpNorm (smoothGradNorm u) 2 volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hgrad_support_sub]
      have hgrad_eq_s_one :
          eLpNorm (smoothGradNorm u) (ENNReal.ofReal 1) (volume.restrict s) =
            eLpNorm (smoothGradNorm u) (ENNReal.ofReal 1) volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hgrad_support_sub_s]
      have hgrad_eq_s_two :
          eLpNorm (smoothGradNorm u) 2 (volume.restrict s) =
            eLpNorm (smoothGradNorm u) 2 volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hgrad_support_sub_s]
      have hgrad_aesm_s :
          AEStronglyMeasurable (smoothGradNorm u) (volume.restrict s) :=
        hgrad_cont.aestronglyMeasurable
      have hsobolev :
        eLpNorm u 2 volume ≤
          (Csob : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 1 volume := by
        have h2p : (1 : ℝ≥0) < Module.finrank ℝ E := by
          rw [finrank_euclideanSpace_fin, hd_eq_two]
          norm_num
        have hpq :
            ((1 : ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ ≤
              ((2 : ℝ≥0) : ℝ)⁻¹ := by
          rw [finrank_euclideanSpace_fin, hd_eq_two]
          norm_num
        simpa [Csob] using
          (MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le
            (μ := volume) (F := ℝ) (u := u) (s := s) hu1 hu_support_sub_s
            (p := (1 : ℝ≥0)) (q := (2 : ℝ≥0)) (by norm_num) h2p hpq hs_bdd)
      have hgrad_eq_one :
          eLpNorm (fderiv ℝ u) 1 volume =
            eLpNorm (smoothGradNorm u) 1 volume := by
        calc
          eLpNorm (fderiv ℝ u) 1 volume
              = eLpNorm (fun x => ‖fderiv ℝ u x‖) 1 volume := by
                  exact (eLpNorm_norm (f := fderiv ℝ u) (p := (1 : ℝ≥0∞)) (μ := volume)).symm
          _ = eLpNorm (smoothGradNorm u) 1 volume := by
                exact eLpNorm_congr_ae (Eventually.of_forall fun x =>
                  norm_fderiv_eq_smoothGradNorm (u := u) (x := x))
      have hsobolev' :
        eLpNorm u 2 volume ≤
          (Csob : ℝ≥0∞) * eLpNorm (smoothGradNorm u) 1 volume := by
        rwa [hgrad_eq_one] at hsobolev
      have hcompare :
        eLpNorm (smoothGradNorm u) 1 (volume.restrict s) ≤
          eLpNorm (smoothGradNorm u) 2 (volume.restrict s) *
            (volume s) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) := by
        simpa [s, Measure.restrict_apply_univ] using
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (μ := volume.restrict s) (f := smoothGradNorm u)
            (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hgrad_aesm_s)
      rw [hu_eq_full, hgrad_eq_full]
      calc
        eLpNorm u 2 volume
            ≤ (Csob : ℝ≥0∞) * eLpNorm (smoothGradNorm u) 1 volume := hsobolev'
        _ = (Csob : ℝ≥0∞) * eLpNorm (smoothGradNorm u) 1 (volume.restrict s) := by
              congr 1
              simpa using hgrad_eq_s_one.symm
        _ ≤ (Csob : ℝ≥0∞) *
              (eLpNorm (smoothGradNorm u) 2 (volume.restrict s) *
                (volume s) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))) := by
              gcongr
        _ = C * eLpNorm (smoothGradNorm u) 2 volume := by
              rw [hgrad_eq_s_two]
              dsimp [C]
              rw [mul_assoc, mul_comm (eLpNorm (smoothGradNorm u) 2 volume) ((volume s) ^ _)]
  · have hne : 2 ≠ d := by
      intro h
      exact hd_eq_two h.symm
    have hd_gt_two : 2 < d := lt_of_le_of_ne hd hne
    let Csob : ℝ≥0 := MeasureTheory.eLpNormLESNormFDerivOfLeConst ℝ volume s 2 2
    let C : ℝ≥0∞ := Csob
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      exact ENNReal.coe_lt_top
    · intro u hu hu_cpt hu_sub
      have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
      have hu_support_sub : Function.support u ⊆ Ω := subset_closure.trans hu_sub
      have hu_support_sub_s : Function.support u ⊆ s := hu_support_sub.trans hΩ_sub
      have hgrad_support_sub : Function.support (smoothGradNorm u) ⊆ Ω :=
        support_smoothGradNorm_subset_tsupport.trans hu_sub
      have hu_eq_full :
          eLpNorm u 2 (volume.restrict Ω) = eLpNorm u 2 volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hu_support_sub]
      have hgrad_eq_full :
          eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω) =
            eLpNorm (smoothGradNorm u) 2 volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hgrad_support_sub]
      have hsobolev :
        eLpNorm u 2 volume ≤
          (Csob : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
        have h2p : (2 : ℝ≥0) < Module.finrank ℝ E := by
          rw [finrank_euclideanSpace_fin]
          exact_mod_cast hd_gt_two
        simpa [Csob] using
          (MeasureTheory.eLpNorm_le_eLpNorm_fderiv
            (μ := volume) (F := ℝ) (u := u) (s := s) hu1 hu_support_sub_s
            (p := (2 : ℝ≥0)) (by norm_num) h2p hs_bdd)
      have hgrad_eq_two :
          eLpNorm (fderiv ℝ u) 2 volume =
            eLpNorm (smoothGradNorm u) 2 volume := by
        calc
          eLpNorm (fderiv ℝ u) 2 volume
              = eLpNorm (fun x => ‖fderiv ℝ u x‖) 2 volume := by
                  exact (eLpNorm_norm (f := fderiv ℝ u) (p := (2 : ℝ≥0∞)) (μ := volume)).symm
          _ = eLpNorm (smoothGradNorm u) 2 volume := by
                exact eLpNorm_congr_ae (Eventually.of_forall fun x =>
                  norm_fderiv_eq_smoothGradNorm (u := u) (x := x))
      have hsobolev' :
        eLpNorm u 2 volume ≤
          (Csob : ℝ≥0∞) * eLpNorm (smoothGradNorm u) 2 volume := by
        rwa [hgrad_eq_two] at hsobolev
      rw [hu_eq_full, hgrad_eq_full]
      calc
        eLpNorm u 2 volume
            ≤ (Csob : ℝ≥0∞) * eLpNorm (smoothGradNorm u) 2 volume := hsobolev'
        _ = C * eLpNorm (smoothGradNorm u) 2 volume := by
              rfl
end DeGiorgi
