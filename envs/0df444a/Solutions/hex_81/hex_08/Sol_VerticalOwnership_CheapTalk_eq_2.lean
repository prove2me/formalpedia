-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:29:27.317084+00:00
-- url     : https://prove2.me/submissions/998c57bc-b92a-4fd3-bcff-1879a03bbeb2

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology
namespace VerticalOwnership.CheapTalk


lemma ind_int (a b e : ℝ) (h : a < e) :
    ∫ x in a..b, (Set.Ici e).indicator (fun _ => (1:ℝ)) x = max (b - e) 0 := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ici]
    simp only [integral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have : Set.Ioc a b ∩ Set.Ici e = Set.Icc e b := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]; constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
    rw [this]
    simp [Measure.real, Real.volume_Icc]
    rcases le_total e b with h1 | h1
    · simp [h1, max_eq_left (sub_nonneg.2 h1)]
    · simp [h1]; rw [ENNReal.ofReal_of_nonpos (by linarith)]; simp
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ici]
    have : Set.Ioc b a ∩ Set.Ici e = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith [h1.2]
    rw [this]; simp; linarith

lemma cdf_int (P : Measure ℝ) [IsProbabilityMeasure P] (a b : ℝ) (ha : cdf P a = 0) :
    ∫ e, max (b - e) 0 ∂P = ∫ x in a..b, cdf P x := by
  have hae : ∀ᵐ e ∂P, a < e := by
    have : P (Set.Iic a) = 0 := by
      have := ProbabilityTheory.cdf_eq_real P a
      rw [ha] at this
      have h2 : P.real (Set.Iic a) = 0 := this.symm
      rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    rw [ae_iff]
    convert this using 2
    ext e; simp
  have h1 : ∫ e, max (b - e) 0 ∂P = ∫ e, (∫ x in a..b, (Set.Ici e).indicator (fun _ => (1:ℝ)) x) ∂P := by
    apply integral_congr_ae
    filter_upwards [hae] with e he
    exact (ind_int a b e he).symm
  rw [h1]
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  have h2 : ∀ x, cdf P x = ∫ e, (Set.Ici e).indicator (fun _ => (1:ℝ)) x ∂P := by
    intro x
    have : (fun e : ℝ => (Set.Ici e).indicator (fun _ => (1:ℝ)) x) = (Set.Iic x).indicator (fun _ => (1:ℝ)) := by
      ext e; simp [Set.indicator, Set.mem_Ici, Set.mem_Iic]
    rw [this, integral_indicator measurableSet_Iic]
    simp [ProbabilityTheory.cdf_eq_real, Measure.real]
  simp_rw [h2, ← integral_smul]
  apply integral_integral_swap
  have hm : Measurable (fun p : ℝ × ℝ => (if a ≤ b then (1:ℝ) else -1) • (Set.Ici p.1).indicator (fun _ => (1:ℝ)) p.2) := by
    have : (fun p : ℝ × ℝ => (Set.Ici p.1).indicator (fun _ => (1:ℝ)) p.2) = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ => (1:ℝ)) := by
      ext p; simp [Set.indicator]
    have hm0 : Measurable (fun p : ℝ × ℝ => (Set.Ici p.1).indicator (fun _ => (1:ℝ)) p.2) := by
      rw [this]; exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
    exact hm0.const_smul (if a ≤ b then (1:ℝ) else -1)
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  refine Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro p
  simp only [Function.uncurry]
  by_cases h : a ≤ b <;> by_cases h' : p.1 ≤ p.2 <;> simp [h, h', Set.indicator]

lemma int_pos (P : Measure ℝ) [IsProbabilityMeasure P] (hi : Integrable id P) (c : ℝ) :
    Integrable (fun e : ℝ => max (c - e) 0) P := by
  have : Integrable (fun e : ℝ => c - e) P := (integrable_const c).sub hi
  exact this.pos_part

lemma cdf_mono_ii (P : Measure ℝ) [IsProbabilityMeasure P] (a b : ℝ) :
    IntervalIntegrable (fun x => cdf P x) volume a b :=
  (cdf P).mono.intervalIntegrable

end VerticalOwnership.CheapTalk

open VerticalOwnership.CheapTalk

theorem solution (M : VerticalOwnership.CheapTalk.Model) (hM : M.Standing) (μ q K : ℝ) (hμ : μ = M.μL ∨ μ = M.μH)
    (hqK : q ≤ K) :
    M.πs μ q K = M.w * (K - ∫ x in q - μ..K - μ, cdf M.P x) - M.c * K ∧
    M.πs μ q K = M.w * (M.zs * K - ∫ x in q - μ..K - μ, cdf M.P x) := by
  haveI := hM.prob
  have hi := hM.integrable
  have hA := VerticalOwnership.CheapTalk.cdf_int M.P M.εlo (K - μ) hM.cdf_εlo
  have hB := VerticalOwnership.CheapTalk.cdf_int M.P M.εlo (q - μ) hM.cdf_εlo
  have iA := VerticalOwnership.CheapTalk.int_pos M.P hi (K - μ)
  have iB := VerticalOwnership.CheapTalk.int_pos M.P hi (q - μ)
  have hadd : ∫ x in M.εlo..K - μ, cdf M.P x = (∫ x in M.εlo..q - μ, cdf M.P x) + ∫ x in q - μ..K - μ, cdf M.P x :=
    (intervalIntegral.integral_add_adjacent_intervals (VerticalOwnership.CheapTalk.cdf_mono_ii _ _ _) (VerticalOwnership.CheapTalk.cdf_mono_ii _ _ _)).symm
  have key : M.πs μ q K = M.w * (K - ∫ x in q - μ..K - μ, cdf M.P x) - M.c * K := by
    unfold VerticalOwnership.CheapTalk.Model.πs
    have e1 : ∀ e : ℝ, M.w * min K (max (μ + e) q) - M.c * K
        = (M.w * K - M.c * K) - M.w * max (K - μ - e) 0 + M.w * max (q - μ - e) 0 := by
      intro e
      rcases le_total (μ + e) q with h | h
      · rw [max_eq_right h, min_eq_right hqK, max_eq_right (by linarith : K - μ - e ≥ 0) |> fun _ => max_eq_left (by linarith : (0:ℝ) ≤ K - μ - e), max_eq_left (by linarith : (0:ℝ) ≤ q - μ - e)]; ring
      · rw [max_eq_left h]
        rcases le_total (μ + e) K with h2 | h2
        · rw [min_eq_right h2, max_eq_left (by linarith : (0:ℝ) ≤ K - μ - e), max_eq_right (by linarith : q - μ - e ≤ 0)]; ring
        · rw [min_eq_left h2, max_eq_right (by linarith : K - μ - e ≤ 0), max_eq_right (by linarith : q - μ - e ≤ 0)]; ring
    simp_rw [e1]
    rw [← hA, ← hB] at hadd
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul]
    · simp [integral_const_mul]; rw [hadd]; ring
    all_goals first
      | exact integrable_const _
      | exact iA.const_mul _
      | exact iB.const_mul _
      | exact (integrable_const _).sub (iA.const_mul _)
  refine ⟨key, ?_⟩
  rw [key]
  unfold VerticalOwnership.CheapTalk.Model.zs
  have : M.w ≠ 0 := by linarith [hM.c_pos, hM.c_lt_w]
  field_simp
  ring

