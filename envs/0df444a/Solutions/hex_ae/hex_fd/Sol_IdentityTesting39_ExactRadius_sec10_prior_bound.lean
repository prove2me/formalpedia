-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec10_prior_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:33.637806+00:00
-- url     : https://prove2.me/submissions/76f0217d-ee8a-46a0-9eb1-98c16dbf7b3c

import Theorems.hex_f8.hex_37.Thm_IdentityTesting39_ExactRadius_sec10_poissonization
import Theorems.hex_b8.hex_33.Thm_IdentityTesting39_ExactRadius_sec10_poisson_tail
import Theorems.hex_8d.hex_4d.Thm_IdentityTesting39_ExactRadius_sec10_amplification

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat
open IdentityTesting39.ExactRadius

namespace S10M

lemma measurable_poisson_coord {ι : Type} (n : ℝ) (i : ι) (k : ℕ) :
    Measurable (fun p : ι → ℝ => poissonMeasure (Real.toNNReal (n * p i)) {k}) := by
  simp_rw [poissonMeasure_singleton]
  apply Measurable.ennreal_ofReal
  have h : Measurable (fun p : ι → ℝ => ((Real.toNNReal (n * p i) : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp
      (measurable_const.mul (measurable_pi_apply i)))
  exact ((Real.measurable_exp.comp h.neg).mul (h.pow_const k)).div_const _

lemma lintegral_PE {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) (g : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ X, g X ∂poissonExperiment n p =
      ∑' X, g X * ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {X i} := by
  rw [lintegral_countable']
  simp [poissonExperiment, Measure.pi_singleton]

lemma measurable_lintegral_PE {ι : Type} [Fintype ι] (n : ℝ) (g : (ι → ℕ) → ℝ≥0∞) :
    Measurable (fun p : ι → ℝ => ∫⁻ X, g X ∂poissonExperiment n p) := by
  simp_rw [lintegral_PE]
  exact Measurable.ennreal_tsum fun X => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => measurable_poisson_coord n i (X i))

lemma lintegral_mixture {ι : Type} [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ))
    (g : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ X, g X ∂poissonMixture n π = ∫⁻ p, ∫⁻ X, g X ∂poissonExperiment n p ∂π := by
  have hm : ∀ X : ι → ℕ, Measurable (fun p : ι → ℝ =>
      ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {X i}) := fun X =>
    Finset.measurable_prod _ fun i _ => measurable_poisson_coord n i (X i)
  have h1 : ∫⁻ p, ∑' X, g X * ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {X i} ∂π =
      ∑' X, ∫⁻ p, g X * ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {X i} ∂π :=
    lintegral_tsum (fun X => ((hm X).const_mul (g X)).aemeasurable)
  simp_rw [lintegral_PE]
  rw [h1, poissonMixture, lintegral_sum_measure]
  congr 1; ext X
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, lintegral_const_mul _ (hm X), mul_comm]

lemma isProb_mixture {ι : Type} [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ))
    (hπ : IsProbabilityMeasure π) : IsProbabilityMeasure (poissonMixture n π) := by
  constructor
  have := lintegral_mixture n π (fun _ => 1)
  simp only [lintegral_const, one_mul] at this
  rw [this]
  have hPE : ∀ p : ι → ℝ, poissonExperiment n p Set.univ = 1 := by
    intro p
    have : IsProbabilityMeasure (poissonExperiment n p) := by
      unfold poissonExperiment; infer_instance
    exact measure_univ
  simp [hPE]

lemma tv_compare {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : Ω → ℝ) (hG : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) :
    (∫⁻ x, ENNReal.ofReal (G x) ∂μ).toReal ≤
      (∫⁻ x, ENNReal.ofReal (G x) ∂ν).toReal + MarkovChainCLT.tvDist μ ν := by
  classical
  set A : Set Ω := {x | ν {x} < μ {x}}
  have hGle : ∀ x, ENNReal.ofReal (G x) ≤ 1 := fun x => ENNReal.ofReal_le_one.2 (hG x).2
  have h1 : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (G x) ∂ν + ∑' x, (μ {x} - ν {x}) := by
    rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    calc ENNReal.ofReal (G x) * μ {x} ≤ ENNReal.ofReal (G x) * (ν {x} + (μ {x} - ν {x})) := by
          gcongr; exact le_add_tsub
      _ = ENNReal.ofReal (G x) * ν {x} + ENNReal.ofReal (G x) * (μ {x} - ν {x}) := by ring
      _ ≤ ENNReal.ofReal (G x) * ν {x} + 1 * (μ {x} - ν {x}) := by gcongr; exact hGle x
      _ = _ := by rw [one_mul]
  have hA : ∀ (ρ : Measure Ω), ρ A = ∑' x, A.indicator (fun x => ρ {x}) x := by
    intro ρ
    rw [← lintegral_indicator_one (Set.to_countable A).measurableSet, lintegral_countable']
    congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx]
  have h2 : μ A = ν A + ∑' x, (μ {x} - ν {x}) := by
    rw [hA μ, hA ν, ← ENNReal.tsum_add]
    congr 1; ext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      exact (add_tsub_cancel_of_le (le_of_lt hx)).symm
    · simp only [Set.indicator_of_notMem hx, zero_add]
      have : μ {x} ≤ ν {x} := not_lt.1 hx
      exact (tsub_eq_zero_of_le this).symm
  have hfin : ∑' x, (μ {x} - ν {x}) ≠ ⊤ := by
    intro h; rw [h, add_top] at h2; exact measure_ne_top μ A h2
  have h3 : (∑' x, (μ {x} - ν {x})).toReal ≤ MarkovChainCLT.tvDist μ ν := by
    have hval : (∑' x, (μ {x} - ν {x})).toReal = (μ A).toReal - (ν A).toReal := by
      rw [h2, ENNReal.toReal_add (measure_ne_top ν A) hfin]; ring
    rw [hval]
    refine le_trans (le_abs_self _) (le_csSup ?_ ⟨A, (Set.to_countable A).measurableSet, rfl⟩)
    refine ⟨1, ?_⟩
    rintro r ⟨B, _, rfl⟩
    have a1 : (μ B).toReal ≤ 1 := by
      have := prob_le_one (μ := μ) (s := B); exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
    have a2 : (ν B).toReal ≤ 1 := by
      have := prob_le_one (μ := ν) (s := B); exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ B), ENNReal.toReal_nonneg (a := ν B)]
  have hfin2 : ∫⁻ x, ENNReal.ofReal (G x) ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top ν Set.univ) ?_
    rw [← lintegral_one]; exact lintegral_mono fun x => hGle x
  calc (∫⁻ x, ENNReal.ofReal (G x) ∂μ).toReal
      ≤ (∫⁻ x, ENNReal.ofReal (G x) ∂ν + ∑' x, (μ {x} - ν {x})).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin2, hfin⟩) h1
    _ = _ + _ := ENNReal.toReal_add hfin2 hfin
    _ ≤ _ := by linarith

end S10M

open S10M

theorem solution (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε n : ℝ) (π : Measure (ι → ℝ)),
      ProbabilityVector q → 0 < ε → 0 < n → NormalizedPrior π →
      ENNReal.ofReal ρ ≤ farMass q ε π →
      MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n q) ≤ ρ/2 →
      ∀ m ∈ admissibleSizes q ε, c*n ≤ (m : ℝ) := by
  obtain ⟨B, hB, hamp⟩ := sec10_amplification (ρ/10) (by positivity)
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨min (1/(4*(B:ℝ))) (1/5 : ℝ), by positivity, ?_⟩
  intro ι _ q ε n π hq hε hn hπ hfar htv m hm
  obtain ⟨f, hf⟩ := hm
  classical
  -- the far set meets the probability vectors
  set far : Set (ι → ℝ) := {p | ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q}
  have hnull : π {p | ¬ ProbabilityVector p} = 0 := ae_iff.1 hπ.2
  have hfarpos : 0 < π far := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ) hfar
  have hexists : ∃ p, ProbabilityVector p ∧ ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q := by
    by_contra h
    push_neg at h
    have : far ⊆ {p | ¬ ProbabilityVector p} := fun p hp hpv => (not_lt.2 (h p hpv)) hp
    exact absurd (measure_mono_null this hnull) hfarpos.ne'
  obtain ⟨p0, hp0, hp0far⟩ := hexists
  -- m ≥ 1
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      subst h0
      have h1 := hf.2.1
      have h2 := hf.2.2 p0 hp0 hp0far
      simp [sampleExpectation] at h1 h2
      linarith
    · exact h0
  by_contra hlt
  push_neg at hlt
  -- small n
  by_cases hn5 : n < 5
  · have : min (1/(4*(B:ℝ))) (1/5 : ℝ) * n ≤ 1/5 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le
    have : (1:ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  push_neg at hn5
  have hMle : ((B * m : ℕ) : ℝ) < n / 4 := by
    have h1 : min (1/(4*(B:ℝ))) (1/5 : ℝ) * n ≤ 1/(4*B) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
    have h2 : (m : ℝ) < 1/(4*B) * n := lt_of_lt_of_le hlt h1
    push_cast
    have : (B:ℝ) * m < B * (1/(4*B) * n) := mul_lt_mul_of_pos_left h2 hBr
    calc (B:ℝ) * m < B * (1/(4*B) * n) := this
      _ = n / 4 := by field_simp
  obtain ⟨F, hF01, hFnull, hFalt⟩ := hamp ι q ε m f hq hf
  obtain ⟨G, hG01, hGexp⟩ := sec10_poissonization (B * m) F hF01
  set P := (poissonMeasure (Real.toNNReal n) {k | B * m ≤ k}).toReal with hPdef
  have hP1 : P ≤ 1 := by
    rw [hPdef]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one)
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPtail := sec10_poisson_tail n hn.le (B * m)
  -- integrals as lintegrals
  have hGnn : ∀ X, 0 ≤ G X := fun X => (hG01 X).1
  have hPEprob : ∀ p : ι → ℝ, IsProbabilityMeasure (poissonExperiment n p) := by
    intro p; unfold poissonExperiment; infer_instance
  have hlin : ∀ p : ι → ℝ, ∫ X, G X ∂poissonExperiment n p =
      (∫⁻ X, ENNReal.ofReal (G X) ∂poissonExperiment n p).toReal := fun p =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hGnn)
      (measurable_of_countable G).aestronglyMeasurable
  have hlinfin : ∀ p : ι → ℝ, ∫⁻ X, ENNReal.ofReal (G X) ∂poissonExperiment n p ≠ ⊤ := by
    intro p
    refine ne_top_of_le_ne_top (measure_ne_top (poissonExperiment n p) Set.univ) ?_
    rw [← lintegral_one]; exact lintegral_mono fun X => ENNReal.ofReal_le_one.2 (hG01 X).2
  -- null side
  have hnullG : ∫ X, G X ∂poissonExperiment n q ≤ ρ/10 := by
    rw [hGexp n q hn.le hq]
    have hE0 : 0 ≤ sampleExpectation q (B*m) F :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hq.1 _) (hF01 x).1
    calc P * sampleExpectation q (B*m) F ≤ 1 * sampleExpectation q (B*m) F := by gcongr
      _ ≤ ρ/10 := by linarith
  -- alternative side, as lintegral
  set a : ℝ := P * (1 - ρ/10) with ha
  have ha0 : 0 ≤ a := mul_nonneg hP0 (by linarith)
  have halt : ∀ p, ProbabilityVector p → ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
      ENNReal.ofReal a ≤ ∫⁻ X, ENNReal.ofReal (G X) ∂poissonExperiment n p := by
    intro p hp hpf
    rw [← ENNReal.ofReal_toReal (hlinfin p), ← hlin p, hGexp n p hn.le hp]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hFalt p hp hpf) hP0)
  set h : (ι → ℝ) → ℝ≥0∞ := fun p => ∫⁻ X, ENNReal.ofReal (G X) ∂poissonExperiment n p
  have hmeas : Measurable h := measurable_lintegral_PE n _
  set T := {p | ENNReal.ofReal a ≤ h p}
  have hfarT : π far ≤ π T := by
    calc π far ≤ π (T ∪ {p | ¬ ProbabilityVector p}) := by
          refine measure_mono fun p hp => ?_
          by_cases hpv : ProbabilityVector p
          · exact Or.inl (halt p hpv hp)
          · exact Or.inr hpv
      _ ≤ π T + π {p | ¬ ProbabilityVector p} := measure_union_le _ _
      _ = π T := by rw [hnull, add_zero]
  have hmixlow : ENNReal.ofReal a * ENNReal.ofReal ρ ≤ ∫⁻ X, ENNReal.ofReal (G X) ∂poissonMixture n π := by
    rw [lintegral_mixture]
    calc ENNReal.ofReal a * ENNReal.ofReal ρ ≤ ENNReal.ofReal a * π T := by
          gcongr; exact hfar.trans hfarT
      _ ≤ ∫⁻ p, h p ∂π := mul_meas_ge_le_lintegral hmeas _
  have := hπ.1
  have := isProb_mixture n π hπ.1
  have hcmp := tv_compare (poissonMixture n π) (poissonExperiment n q) G hG01
  have hmixfin : ∫⁻ X, ENNReal.ofReal (G X) ∂poissonMixture n π ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top (poissonMixture n π) Set.univ) ?_
    rw [← lintegral_one]; exact lintegral_mono fun X => ENNReal.ofReal_le_one.2 (hG01 X).2
  have hlowreal : a * ρ ≤ (∫⁻ X, ENNReal.ofReal (G X) ∂poissonMixture n π).toReal := by
    have := ENNReal.toReal_mono hmixfin hmixlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hρ.le] at this
  rw [← hlin q] at hcmp
  -- combine: a ρ ≤ ρ/10 + ρ/2
  have hkey : a * ρ ≤ ρ/10 + ρ/2 := by linarith
  have hP23 : P ≤ 2/3 := by
    have h1 : P * (1 - ρ/10) ≤ 6/10 := by
      have := hkey; rw [ha] at this
      have h2 : P * (1 - ρ/10) * ρ ≤ (6/10) * ρ := by linarith
      exact le_of_mul_le_mul_right h2 hρ
    nlinarith
  -- tail
  have hexp : Real.exp (((B * m : ℕ) : ℝ) - n/2) < 1/3 := by
    have h1 : ((B * m : ℕ) : ℝ) - n/2 ≤ -(5/4) := by linarith
    have h2 : Real.exp (5/4) > 3 := by
      have := Real.quadratic_le_exp_of_nonneg (x := (5/4:ℝ)) (by norm_num); linarith
    calc Real.exp (((B * m : ℕ) : ℝ) - n/2) ≤ Real.exp (-(5/4)) := Real.exp_le_exp.2 h1
      _ = 1 / Real.exp (5/4) := by rw [Real.exp_neg]; ring
      _ < 1/3 := by
          rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith
