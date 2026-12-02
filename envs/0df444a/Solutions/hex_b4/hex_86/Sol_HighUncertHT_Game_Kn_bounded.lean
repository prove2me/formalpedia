-- Prove2me | solution 1 for HighUncertHT.Game.Kn_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:08:48.827866+00:00
-- url     : https://prove2.me/submissions/78af4a47-4ef5-4978-a1c6-6bf7bc3559e7

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HighUncertHT.Game.KnB

lemma moments {π : ProbabilityMeasure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M) :
    Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) ∧
      ∫ x, x ^ 4 ∂(π : Measure ℝ) ≤ M.toReal := by
  have hint : Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) := by
    refine ⟨(continuous_pow 4).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ x, ‖x ^ 4‖ₑ ∂(π : Measure ℝ) = ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) := by
          congr 1; funext x
          rw [Real.enorm_eq_ofReal (by positivity)]
      _ ≤ M := h4
      _ < ⊤ := hM.lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (continuous_pow 4).aestronglyMeasurable]
  exact ENNReal.toReal_mono hM h4

lemma abs_le_one_add_pow4 (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  rcases le_or_gt |x| 1 with h | h
  · have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h1 : |x| ≤ |x| ^ 4 := by
      have : 1 ≤ |x| ^ 3 := one_le_pow₀ h.le
      nlinarith [abs_nonneg x]
    rw [show x ^ 4 = |x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    linarith

lemma sq_le_one_add_pow4 (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma mean_halfVar_bound {π : ProbabilityMeasure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M) :
    |mean π| ≤ 1 + M.toReal ∧ |halfVar π| ≤ (1 + M.toReal) + (1 + M.toReal) ^ 2 := by
  obtain ⟨hint, hle⟩ := moments hM h4
  have hint1 : Integrable (fun x : ℝ => 1 + x ^ 4) (π : Measure ℝ) := (integrable_const 1).add hint
  have hI1 : ∫ x, (1 + x ^ 4) ∂(π : Measure ℝ) ≤ 1 + M.toReal := by
    rw [integral_add (integrable_const 1) hint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have habs : Integrable (fun x : ℝ => x) (π : Measure ℝ) :=
    hint1.mono' continuous_id.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using abs_le_one_add_pow4 x)
  have hsq : Integrable (fun x : ℝ => x ^ 2) (π : Measure ℝ) :=
    hint1.mono' (continuous_pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sq_le_one_add_pow4 x)
  have hm : |mean π| ≤ 1 + M.toReal := by
    unfold mean
    refine (abs_integral_le_integral_abs).trans ?_
    refine le_trans (integral_mono habs.abs hint1 fun x => abs_le_one_add_pow4 x) hI1
  refine ⟨hm, ?_⟩
  have hv0 : 0 ≤ halfVar π := by
    unfold halfVar
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  rw [abs_of_nonneg hv0]
  unfold halfVar
  have hcent : Integrable (fun x : ℝ => 2 * x ^ 2 + 2 * mean π ^ 2) (π : Measure ℝ) :=
    (hsq.const_mul 2).add (integrable_const _)
  have h2 : ∫ x, (x - mean π) ^ 2 ∂(π : Measure ℝ) ≤
      ∫ x, (2 * x ^ 2 + 2 * mean π ^ 2) ∂(π : Measure ℝ) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hcent
      (Eventually.of_forall fun x => ?_)
    nlinarith [sq_nonneg (x + mean π)]
  have h3 : ∫ x, (2 * x ^ 2 + 2 * mean π ^ 2) ∂(π : Measure ℝ) ≤
      2 * (1 + M.toReal) + 2 * (1 + M.toReal) ^ 2 := by
    rw [integral_add (hsq.const_mul 2) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have : ∫ x, x ^ 2 ∂(π : Measure ℝ) ≤ 1 + M.toReal :=
      le_trans (integral_mono hsq hint1 fun x => sq_le_one_add_pow4 x) hI1
    have : mean π ^ 2 ≤ (1 + M.toReal) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    linarith
  linarith


lemma compact_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ K, |q.1| ≤ R ∧ |q.2| ≤ R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).1 hK.isBounded
  refine ⟨max r 0, le_max_right _ _, fun q hq => ?_⟩
  have h := hr hq
  rw [Metric.mem_closedBall, Prod.dist_eq] at h
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at h
  exact ⟨(le_max_left _ _).trans (h.trans (le_max_left _ _)) |>.trans' le_rfl,
    (le_max_right _ _).trans (h.trans (le_max_left _ _))⟩

end HighUncertHT.Game.KnB

open HighUncertHT.Game HighUncertHT.Game.KnB in
theorem solution {L : ℕ} (S : Setting L) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ ℓ : Fin L, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B := by
  obtain ⟨M, hM, h4⟩ := S.moment4
  set m := M.toReal
  set C0 := (1 + m) + (1 + m) ^ 2
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C0 := by positivity
  have hex : ∀ ℓ : Fin L, ∃ R : ℝ, 0 ≤ R ∧ ∃ N : ℕ, ∀ n : ℕ, ∀ p ∈ S.Kn n ℓ,
      |p.1| ≤ R + 1 + Real.sqrt N * (1 + m + 1 / S.μ ℓ) + C0 ∧
      |p.2| ≤ R + 1 + Real.sqrt N * (1 + m + 1 / S.μ ℓ) + C0 := by
    intro ℓ
    obtain ⟨R, hR0, hR⟩ := compact_bound (S.K_compact ℓ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((S.hausdorff ℓ).eventually (gt_mem_nhds zero_lt_one))
    refine ⟨R, hR0, N, fun n p hp => ?_⟩
    have hμ := S.μ_pos ℓ
    have hextra : 0 ≤ Real.sqrt N * (1 + m + 1 / S.μ ℓ) := by positivity
    rcases le_or_gt N n with hn | hn
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp (hN n hn)
      rw [edist_dist, ENNReal.ofReal_lt_one] at hpq
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hpq
      have h1 := (le_max_left _ _).trans_lt hpq
      have h2 := (le_max_right _ _).trans_lt hpq
      have hq1 := (hR q hq).1
      have hq2 := (hR q hq).2
      constructor
      · have : |p.1| ≤ |q.1| + |p.1 - q.1| := by
          have := abs_add_le q.1 (p.1 - q.1); simp at this; linarith [abs_sub_comm p.1 q.1]
        linarith
      · have : |p.2| ≤ |q.2| + |p.2 - q.2| := by
          have := abs_add_le q.2 (p.2 - q.2); simp at this; linarith [abs_sub_comm p.2 q.2]
        linarith
    · obtain ⟨π, hπ, rfl⟩ := hp
      obtain ⟨hmean, hvar⟩ := mean_halfVar_bound hM (h4 n ℓ π hπ)
      constructor
      · simp only
        unfold drift
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hs : Real.sqrt n ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hn.le)
        have hd : |mean π - 1 / S.μ ℓ| ≤ 1 + m + 1 / S.μ ℓ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_pos (one_div_pos.2 hμ)]
          linarith
        have := mul_le_mul hs hd (abs_nonneg _) (Real.sqrt_nonneg _)
        linarith
      · simp only
        linarith
  choose R hR0 N hN using hex
  refine ⟨∑ ℓ, (R ℓ + 1 + Real.sqrt (N ℓ) * (1 + m + 1 / S.μ ℓ) + C0), fun n ℓ p hp => ?_⟩
  have hle : R ℓ + 1 + Real.sqrt (N ℓ) * (1 + m + 1 / S.μ ℓ) + C0 ≤
      ∑ ℓ, (R ℓ + 1 + Real.sqrt (N ℓ) * (1 + m + 1 / S.μ ℓ) + C0) :=
    Finset.single_le_sum (f := fun ℓ => R ℓ + 1 + Real.sqrt (N ℓ) * (1 + m + 1 / S.μ ℓ) + C0)
      (fun i _ => by have := hR0 i; have := S.μ_pos i; positivity) (Finset.mem_univ ℓ)
  exact ⟨(hN ℓ n p hp).1.trans hle, (hN ℓ n p hp).2.trans hle⟩
