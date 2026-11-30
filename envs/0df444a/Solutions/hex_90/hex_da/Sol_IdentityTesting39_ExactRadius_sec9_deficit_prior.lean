-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_deficit_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:58.072961+00:00
-- url     : https://prove2.me/submissions/77b4cab9-e9c6-48d6-8c39-43cd1932b18f

import Theorems.hex_fc.hex_ae.Thm_IdentityTesting39_ExactRadius_sec9_prepare
import Theorems.hex_98.hex_07.Thm_IdentityTesting39_ExactRadius_sec9_eq_15_strict_event
import Theorems.hex_d9.hex_24.Thm_IdentityTesting39_ExactRadius_sec9_observation_closeness
import Theorems.hex_c4.hex_75.Thm_IdentityTesting39_ExactRadius_sec9_eq_16_17_bad_event
import Theorems.hex_dd.hex_35.Thm_IdentityTesting39_ExactRadius_sec9_eq_18_19_normalization
import Theorems.hex_23.hex_e7.Thm_IdentityTesting39_ExactRadius_sec9_eq_20_normalization_closeness
open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal

namespace Sec9Help

lemma tv_abs_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ MarkovChainCLT.tvDist μ ν := by
  apply le_csSup
  · refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
    rintro r ⟨B, -, rfl⟩
    have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : (ν B).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have := ENNReal.toReal_nonneg (a := μ B)
    have := ENNReal.toReal_nonneg (a := ν B)
    rw [abs_le]; constructor <;> linarith
  · exact ⟨A, hA, rfl⟩

lemma tv_le_of {X : Type*} [MeasurableSpace X] (μ ν : Measure X) {c : ℝ}
    (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ c) :
    MarkovChainCLT.tvDist μ ν ≤ c := by
  refine csSup_le ⟨|(μ ∅).toReal - (ν ∅).toReal|, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  exact h A hA

lemma tv_triangle {X : Type*} [MeasurableSpace X] (μ ν ρ : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    MarkovChainCLT.tvDist μ ρ ≤ MarkovChainCLT.tvDist μ ν + MarkovChainCLT.tvDist ν ρ := by
  apply tv_le_of
  intro A hA
  calc |(μ A).toReal - (ρ A).toReal|
      ≤ |(μ A).toReal - (ν A).toReal| + |(ν A).toReal - (ρ A).toReal| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (tv_abs_le μ ν hA) (tv_abs_le ν ρ hA)

lemma measurable_poi_prod {ι : Type} [Fintype ι] (n : ℝ) (x : ι → ℕ) :
    Measurable (fun p : ι → ℝ => ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) := by
  simp_rw [poissonMeasure_singleton]
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ennreal_ofReal
  apply Measurable.div_const
  apply Measurable.mul
  · exact (measurable_neg.comp (measurable_coe_nnreal_real.comp
      (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i)))).exp
  · exact (measurable_coe_nnreal_real.comp
      (measurable_real_toNNReal.comp (by fun_prop : Measurable fun p : ι → ℝ => n * p i))).pow_const _

instance poiExp_prob {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) :
    IsProbabilityMeasure (poissonExperiment n p) := by
  unfold poissonExperiment; infer_instance

/-- A Poisson mixture over a finite prior is the finite mixture of product Poisson laws. -/
lemma mix_eq {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (F : (ι → Bool) → ι → ℝ)
    (ρ : Measure (ι → Bool)) :
    poissonMixture n (ρ.map F) = ∑ s, ρ {s} • poissonExperiment n (F s) := by
  have hF : Measurable F := measurable_of_countable F
  rw [Measure.ext_iff_singleton]
  intro x
  rw [poissonMixture, Measure.sum_smul_dirac_singleton, lintegral_map (measurable_poi_prod n x) hF,
    lintegral_fintype, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, poissonExperiment, Measure.pi_singleton, mul_comm]

lemma mix_finite {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℝ) (F : (ι → Bool) → ι → ℝ)
    (ρ : Measure (ι → Bool)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (poissonMixture n (ρ.map F)) := by
  rw [mix_eq]
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

end Sec9Help

open Sec9Help in
theorem solution :
    ∃ j₀ : ℝ, 0 < j₀ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ)
      (x : MomentFamily ι),
      ProbabilityVector q → StrictRadius q ε → 1/256 ≤ ε → 1 ≤ n →
      x ∈ feasibleMoments q ε .all → objective q .all n x ≤ j₀ →
      ∃ π : Measure (ι → ℝ), NormalizedPrior π ∧
        ENNReal.ofReal ((1/152 : ℝ)/2) ≤ farMass q ε π ∧
        MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n q) ≤ (1/152 : ℝ)/4 := by
  obtain ⟨C, hC, hclose⟩ := sec9_observation_closeness
  set j₀ : ℝ := min (1/10^24) ((1/(4000*C))^2) with hj₀def
  have hj₀pos : 0 < j₀ := lt_min (by norm_num) (by positivity)
  refine ⟨j₀, hj₀pos, ?_⟩
  intro ι _ _ q ε n x hq hε hε0 hn hx hobj
  have hεpos : 0 < ε := hε.1
  have hnpos : 0 < n := lt_of_lt_of_le one_pos hn
  obtain ⟨ℓ, u, π, hprep, hT, hΦ⟩ := sec9_prepare q ε x hq hεpos hx
  set j := j₀ with hjdef
  have hM : n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j :=
    le_trans (mul_le_mul_of_nonneg_left hT hnpos.le) (le_trans (le_max_left _ _) hobj)
  have hQ : n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j :=
    le_trans (mul_le_mul_of_nonneg_left hΦ (by positivity)) (le_trans (le_max_right _ _) hobj)
  have hj0 : 0 ≤ j := hj₀pos.le
  have hjsmall : j ≤ 1/10^24 := min_le_left _ _
  -- numeric facts about √j
  set t := Real.sqrt j with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_small : t ≤ 1/10^12 := by
    rw [ht, show (1:ℝ)/10^12 = Real.sqrt ((1/10^12)^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num at hjsmall ⊢; linarith)
  have htC : C * t ≤ 1/4000 := by
    have : t ≤ 1/(4000*C) := by
      rw [ht, show 1/(4000*C) = Real.sqrt ((1/(4000*C))^2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    calc C * t ≤ C * (1/(4000*C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = 1/4000 := by field_simp
  have hjt : j = t^2 := by rw [ht, Real.sq_sqrt hj0]
  have hs : Real.sqrt (2*j) + 4*j ≤ 3*t := by
    have h2 : Real.sqrt (2*j) = Real.sqrt 2 * t := by rw [Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2:ℝ) = Real.sqrt (2^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [h2, hjt]
    nlinarith
  -- the prior
  set ρ := bernoulliProduct π with hρ
  set F : (ι → Bool) → ι → ℝ := fun s => deficitNormalization q ε (twoPointDraw ℓ u s) with hF
  obtain ⟨hρprob, hZ, hbad⟩ :=
    sec9_eq_16_17_bad_event q ε ℓ u π n j hq hprep hεpos hn hj0 hM hQ
  have hFm : Measurable F := measurable_of_countable F
  have hdraw_nonneg : ∀ s i, 0 ≤ twoPointDraw ℓ u s i := by
    intro s i
    unfold twoPointDraw
    obtain ⟨h1, h2, h3, -⟩ := hprep.1 i
    split_ifs <;> linarith
  have hnorm := fun s => sec9_eq_18_19_normalization q (twoPointDraw ℓ u s) ε hq hεpos
    (hdraw_nonneg s)
  refine ⟨ρ.map F, ⟨Measure.isProbabilityMeasure_map hFm.aemeasurable, ?_⟩, ?_, ?_⟩
  · exact (ae_map_iff hFm.aemeasurable (isClosed_stdSimplex ℝ ι).measurableSet).2
      (Filter.Eventually.of_forall fun s => (hnorm s).1)
  · -- far mass
    have hbad' : 8 * (Real.sqrt (2*j) + 4*j) / ε^2 ≤ 1/304 := by
      have hε2 : (1/256:ℝ)^2 ≤ ε^2 := by gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hnd : ∃ i, ℓ i < q i ∧ π i < 1 := by
      by_contra hcon
      push_neg at hcon
      have he : ∀ i, (1 - π i) * (u i - q i) = 0 := by
        intro i
        obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hprep.1 i
        rcases lt_or_ge (π i) 1 with hπ | hπ
        · have := hcon i
          have hlq : ℓ i = q i := le_antisymm h2 (by
            by_contra hh; exact absurd (this (lt_of_not_ge hh)) (not_le.2 hπ))
          rw [hlq, sub_self, mul_zero] at h6
          exact le_antisymm h6 (mul_nonneg (by linarith) (by linarith))
        · rw [le_antisymm h5 hπ]; ring
      have hr : ∀ i, twoPointMean ℓ u π i = q i - π i * (q i - ℓ i) := by
        intro i; have := he i; unfold twoPointMean; linarith
      have hsum : ∑ i, (q i - twoPointMean ℓ u π i) = ε := by
        simp_rw [hr, sub_sub_cancel]; exact hprep.2
      have hqsum : ∑ i, q i = 1 := hq.2
      have hrnn : ∀ i, 0 ≤ twoPointMean ℓ u π i := by
        intro i; obtain ⟨h1, h2, h3, h4, h5, -⟩ := hprep.1 i
        unfold twoPointMean; nlinarith
      -- Sedrakyan
      set S := Finset.univ.filter (fun i => 0 < q i + twoPointMean ℓ u π i)
      have hzero : ∀ i, i ∉ S → q i - twoPointMean ℓ u π i = 0 := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have := hq.1 i; have := hrnn i
        linarith
      have hsumS : ∑ i ∈ S, (q i - twoPointMean ℓ u π i) = ε := by
        rw [← hsum, Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzero i hi)]
      have hgS : ∑ i ∈ S, (q i + twoPointMean ℓ u π i) ≤ 2 := by
        calc ∑ i ∈ S, (q i + twoPointMean ℓ u π i)
            ≤ ∑ i, (q i + twoPointMean ℓ u π i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                (fun i _ _ => add_nonneg (hq.1 i) (hrnn i))
          _ = 2 - ε := by
              rw [Finset.sum_add_distrib]
              have : ∑ i, twoPointMean ℓ u π i = 1 - ε := by
                have := hsum; rw [Finset.sum_sub_distrib, hqsum] at this; linarith
              rw [hqsum, this]; ring
          _ ≤ 2 := by linarith
      have hsed := Finset.sq_sum_div_le_sum_sq_div S (fun i => q i - twoPointMean ℓ u π i)
        (g := fun i => q i + twoPointMean ℓ u π i)
        (fun i hi => (Finset.mem_filter.1 hi).2)
      rw [hsumS] at hsed
      have hTS : ∑ i ∈ S, (q i - twoPointMean ℓ u π i)^2 / (q i + twoPointMean ℓ u π i) ≤
          ∑ i, triangularCost (q i) (twoPointMean ℓ u π i) := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
          unfold triangularCost; rw [show twoPointMean ℓ u π i - q i = 0 by
            have := hzero i hi; linarith]; simp)]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold triangularCost; rw [add_comm (twoPointMean ℓ u π i), ← neg_sub, neg_sq]
      have hgpos : 0 < ∑ i ∈ S, (q i + twoPointMean ℓ u π i) := by
        by_contra hh
        push_neg at hh
        have : ∑ i ∈ S, (q i + twoPointMean ℓ u π i) = 0 := le_antisymm hh
          (Finset.sum_nonneg fun i _ => add_nonneg (hq.1 i) (hrnn i))
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (hq.1 i) (hrnn i))] at this
        have : ∑ i ∈ S, (q i - twoPointMean ℓ u π i) = 0 := Finset.sum_eq_zero fun i hi => by
          have h0 := this i hi; have := hq.1 i; have := hrnn i
          have : q i = 0 := by linarith
          linarith
        linarith
      have hlow : ε^2/2 ≤ ∑ i, triangularCost (q i) (twoPointMean ℓ u π i) := by
        calc ε^2/2 ≤ ε^2 / ∑ i ∈ S, (q i + twoPointMean ℓ u π i) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hgpos hgS
          _ ≤ _ := hsed.trans hTS
      have hε2 : (1/256:ℝ)^2 ≤ ε^2 := by gcongr
      have hTnn : 0 ≤ ∑ i, triangularCost (q i) (twoPointMean ℓ u π i) := le_trans
        (by positivity) hlow
      have : ε^2/2 ≤ j := le_trans hlow (le_trans (le_mul_of_one_le_left hTnn hn) hM)
      nlinarith
    have h15 := sec9_eq_15_strict_event q ε ℓ u π hprep hnd
    set A := {s : ι → Bool | ε < totalDeficit q (twoPointDraw ℓ u s)}
    set B := {s : ι → Bool | GoodNormalization q ε (twoPointDraw ℓ u s)}
    have hsub : A ∩ B ⊆ F ⁻¹' {p | ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q} := by
      rintro s ⟨hA, hB⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, F]
      rw [((hnorm s).2 hB).1]; exact hA
    have hle1 : ρ A ≤ ρ (A ∩ B) + ρ Bᶜ := by
      calc ρ A ≤ ρ ((A ∩ B) ∪ Bᶜ) := measure_mono (fun s hs => by
              by_cases hb : s ∈ B
              · exact Or.inl ⟨hs, hb⟩
              · exact Or.inr hb)
        _ ≤ _ := measure_union_le _ _
    have hBc : ρ Bᶜ ≤ ENNReal.ofReal (8 * (Real.sqrt (2*j) + 4*j) / ε^2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Bᶜ)]
      exact ENNReal.ofReal_le_ofReal hbad
    have key : ENNReal.ofReal ((1/152:ℝ)/2) ≤ ρ (A ∩ B) := by
      have h1 : ENNReal.ofReal ((1/152:ℝ)/2) + ENNReal.ofReal (8 * (Real.sqrt (2*j) + 4*j) / ε^2)
          ≤ ENNReal.ofReal (1/152) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have h2 : ENNReal.ofReal ((1/152:ℝ)/2) + ρ Bᶜ ≤ ρ (A ∩ B) + ρ Bᶜ :=
        le_trans (le_trans (add_le_add_right hBc _) h1) (le_trans h15 hle1)
      exact (ENNReal.add_le_add_iff_right (measure_ne_top ρ _)).1 h2
    unfold farMass
    exact le_trans key (le_trans (measure_mono hsub) (Measure.le_map_apply hFm.aemeasurable _))
  · -- total variation
    haveI := hρprob
    haveI := mix_finite n F ρ
    haveI := mix_finite n (twoPointDraw ℓ u) ρ
    have h20 := sec9_eq_20_normalization_closeness q ε ℓ u π n hq hprep hεpos hnpos.le
    have hcl := hclose ι q ε ℓ u π n j hq hprep hnpos hj0
      (le_trans hjsmall (by norm_num)) hM hQ
    have hsq : 2 * Real.sqrt (2 * n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) / ε) ≤ 1/10000 := by
      have hin : 2 * n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) / ε ≤ (1/20000)^2 := by
        rw [div_le_iff₀ hεpos]
        have : n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) ≤ 3 * t := hZ.trans hs
        nlinarith
      have := Real.sqrt_le_sqrt hin
      rw [Real.sqrt_sq (by norm_num)] at this
      linarith
    have hbad' : 8 * (Real.sqrt (2*j) + 4*j) / ε^2 ≤ 1/10000 := by
      have hε2 : (1/256:ℝ)^2 ≤ ε^2 := by gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc MarkovChainCLT.tvDist (poissonMixture n (ρ.map F)) (poissonExperiment n q)
        ≤ MarkovChainCLT.tvDist (poissonMixture n (ρ.map F))
            (poissonMixture n (ρ.map (twoPointDraw ℓ u))) +
          MarkovChainCLT.tvDist (poissonMixture n (ρ.map (twoPointDraw ℓ u)))
            (poissonExperiment n q) := tv_triangle _ _ _
      _ ≤ (1/10000 + 1/10000) + 1/4000 := by
          refine add_le_add (h20.trans (add_le_add (hbad.trans hbad') hsq)) (hcl.trans htC)
      _ ≤ (1/152:ℝ)/4 := by norm_num
