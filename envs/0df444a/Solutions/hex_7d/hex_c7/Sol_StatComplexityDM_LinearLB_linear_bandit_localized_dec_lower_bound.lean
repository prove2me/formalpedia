-- Prove2me | solution 1 for StatComplexityDM.LinearLB.linear_bandit_localized_dec_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:45:48.056813+00:00
-- url     : https://prove2.me/submissions/463d2bde-df29-4803-988c-80de5944ab44

import Mathlib
import Definitions.hex_e5.hex_0a.Def_StatComplexityDM_LinearLB_Setting
import Theorems.hex_96.hex_f1.Thm_StatComplexityDM_LinearLB_hard_family_lower_bound_measure
import Theorems.hex_cd.hex_c1.Thm_StatComplexityDM_LinearLB_ball_family_hard
import Theorems.hex_19.hex_9f.Thm_StatComplexityDM_LinearLB_ball_family_subset_localized

namespace StatComplexityDM.LinearLB

open MeasureTheory FoundationsRL.GeneralDM

lemma coord_continuous (d : ℕ) (i : Fin d) :
    Continuous fun π : Ball d => (π : EuclideanSpace ℝ (Fin d)) i := by
  fun_prop

lemma hellLin_continuous {d : ℕ} (θ θbar : Ball d) :
    Continuous fun π : Ball d => hellLin θ θbar π := by
  unfold hellLin hellingerSq linModel rad linMean
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, if_true, Bool.false_eq_true, if_false]
  fun_prop

lemma hellLin_nonneg {d : ℕ} (θ θbar π : Ball d) : 0 ≤ hellLin θ θbar π := by
  unfold hellLin hellingerSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_sq_le_one {d : ℕ} (π : Ball d) :
    ∑ i, ((π : EuclideanSpace ℝ (Fin d)) i) ^ 2 ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (π : EuclideanSpace ℝ (Fin d))
  have h1 : ‖(π : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ 1 := by
    have := π.2; have := norm_nonneg (π : EuclideanSpace ℝ (Fin d)); nlinarith
  rw [h] at h1; simpa using h1

lemma sum_le_half {d : ℕ} (hd : 4 ≤ d) (π : Ball d) :
    ∑ i, (π : EuclideanSpace ℝ (Fin d)) i ≤ (d : ℝ) / 2 := by
  have h1 : ∀ i, (π : EuclideanSpace ℝ (Fin d)) i ≤
      ((π : EuclideanSpace ℝ (Fin d)) i) ^ 2 + 1 / 4 := fun i => by
    nlinarith [sq_nonneg ((π : EuclideanSpace ℝ (Fin d)) i - 1 / 2)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib] at h2
  have h3 := sum_sq_le_one π
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

end StatComplexityDM.LinearLB

open MeasureTheory StatComplexityDM.LinearLB in
theorem solution (d : ℕ) (hd : 4 ≤ d) (γ : ℝ)
    (hγ : 2 * (d : ℝ) / 3 ≤ γ) (piStar : Ball d → Ball d) (hpiStar : IsBallArgmax piStar) :
    ∃ θbar : Ball d, ∀ p : ProbabilityMeasure (Ball d),
      ∃ θ ∈ linLocalized piStar θbar (2 * (d : ℝ) / (3 * γ)),
        (d : ℝ) / (12 * γ) ≤
          ∫ π, (gapLin piStar θ π - γ * hellLin θ θbar π) ∂(p : Measure (Ball d)) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := by linarith
  set Δ : ℝ := (d : ℝ) / (3 * γ) with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔ, div_le_one (by positivity)]; linarith
  have hθn : ∀ i : Fin d, ‖Δ • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := fun i => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hΔ0]; exact hΔ1
  let θ : Fin d → Ball d := fun i => ⟨Δ • EuclideanSpace.single i 1, hθn i⟩
  have hθ : ∀ i, ((θ i : Ball d) : EuclideanSpace ℝ (Fin d)) = Δ • EuclideanSpace.single i 1 :=
    fun _ => rfl
  have hard := fun i => ball_family_hard d piStar hpiStar Δ hΔ0 hΔ1 i (θ i) (hθ i)
  refine ⟨ballZero d, fun p => ?_⟩
  have hcoord : ∀ i (π : Ball d), |(π : EuclideanSpace ℝ (Fin d)) i| ≤ 1 := fun i π => by
    have := sum_sq_le_one π
    have hle : ((π : EuclideanSpace ℝ (Fin d)) i) ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fun j => ((π : EuclideanSpace ℝ (Fin d)) j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) this
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hint_coord : ∀ i, Integrable (fun π : Ball d => (π : EuclideanSpace ℝ (Fin d)) i)
      (p : Measure (Ball d)) := fun i =>
    Integrable.of_bound (coord_continuous d i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun π => by rw [Real.norm_eq_abs]; exact hcoord i π)
  obtain ⟨i, hi⟩ := hard_family_lower_bound_measure p d (by omega) Δ (3 / 4 * Δ ^ 2) 0 γ
    hΔ0 (by positivity) hγ0
    (fun i π => gapLin piStar (θ i) π) (fun i π => hellLin (θ i) (ballZero d) π)
    (fun i π => (π : EuclideanSpace ℝ (Fin d)) i)
    (fun i π => ((π : EuclideanSpace ℝ (Fin d)) i) ^ 2)
    (fun i => by
      have : (fun π => gapLin piStar (θ i) π) =
          fun π : Ball d => Δ * (1 - (π : EuclideanSpace ℝ (Fin d)) i) :=
        funext fun π => (hard i π).1
      rw [this]; exact ((integrable_const 1).sub (hint_coord i)).const_mul Δ)
    (fun i => Integrable.of_bound (hellLin_continuous _ _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun π => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hellLin_nonneg _ _ _)]
        have h := (hard i π).2
        have := hcoord i π
        have hs : ((π : EuclideanSpace ℝ (Fin d)) i) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((π : EuclideanSpace ℝ (Fin d)) i)]
        have : Δ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ((π : EuclideanSpace ℝ (Fin d)) i)]))
    hint_coord
    (fun i => Integrable.of_bound ((coord_continuous d i).pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun π => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have := hcoord i π
        nlinarith [abs_nonneg ((π : EuclideanSpace ℝ (Fin d)) i)]))
    (fun i π => (hard i π).1.ge)
    (fun i π => by simpa using (hard i π).2)
    (sum_le_half hd)
    sum_sq_le_one
  refine ⟨θ i, ?_, ?_⟩
  · have h := ball_family_subset_localized d piStar hpiStar Δ hΔ0 hΔ1 i (θ i) (hθ i)
    have he : 2 * Δ = 2 * (d : ℝ) / (3 * γ) := by rw [hΔ]; ring
    rwa [he] at h
  · refine le_trans (le_of_eq ?_) hi
    rw [hΔ]; field_simp; ring
