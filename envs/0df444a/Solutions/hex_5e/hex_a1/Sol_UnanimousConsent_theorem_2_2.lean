-- Prove2me | solution 2 for UnanimousConsent.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:35:32.233936+00:00
-- url     : https://prove2.me/submissions/91d0d602-02f5-4475-a53d-52d9bf31e90f

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2
import Theorems.hex_f1.hex_5e.Thm_UnanimousConsent_theorem_1

open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped Topology ENNReal NNReal
open UnanimousConsent

noncomputable section

private lemma measurableSet_stateSpace : MeasurableSet stateSpace := measurableSet_Icc

private lemma null_singleton (E : Env) (hE : E.Standing) (c : ℝ) : E.G {c} = 0 :=
  hE.G_density Real.volume_singleton

private lemma ae_mem_stateSpace (E : Env) (hE : E.Standing) :
    ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
  rw [Filter.Eventually, mem_ae_iff]
  exact hE.G_supp

private lemma integrableOn_stateSpace_of_bounded {G : Measure ℝ} [IsFiniteMeasure G]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    IntegrableOn f stateSpace G := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine IntegrableOn.of_bound (measure_lt_top G stateSpace) hf_meas.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact hC θ hθ

private lemma integrable_of_bounded_on_stateSpace (E : Env) (hE : E.Standing)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    Integrable f E.G := by
  haveI := hE.G_prob
  obtain ⟨C, hC⟩ := hf_bdd
  refine Integrable.of_bound hf_meas.aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_mem_stateSpace E hE] with θ hθ
  rw [Real.norm_eq_abs]
  exact (hC θ hθ).trans (le_max_left _ _)

private lemma integral_stateSpace_eq_integral (E : Env) (hE : E.Standing)
    {f : ℝ → ℝ} (hf : Integrable f E.G) :
    ∫ θ in stateSpace, f θ ∂E.G = ∫ θ, f θ ∂E.G := by
  have h_compl : ∫ θ in stateSpaceᶜ, f θ ∂E.G = 0 := by
    rw [Measure.restrict_eq_zero.mpr hE.G_supp, integral_zero_measure]
  have h := integral_add_compl measurableSet_stateSpace hf
  rw [h_compl, add_zero] at h
  exact h

/-! ### Weak-* sequential compactness in L^∞(G) on `stateSpace` -/

private lemma lp1_separable (E : Env) (hE : E.Standing) :
    TopologicalSpace.SeparableSpace (Lp ℝ 1 E.G) := by
  haveI := hE.G_prob
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let ext : C(Icc (-1 : ℝ) 1, ℝ) → BoundedContinuousFunction ℝ ℝ := fun f =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (projIcc (-1) 1 hle x), f.continuous.comp continuous_projIcc⟩ (‖f‖ * 2) fun x y => by
        calc dist (f _) (f _) ≤ ‖f _‖ + ‖f _‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = ‖f‖ * 2 := by ring
  have hext_cont : Continuous ext := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {g} hg => ?_⟩
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_) hg
    change dist (g (projIcc (-1) 1 hle x)) (f (projIcc (-1) 1 hle x)) ≤ dist g f
    rw [dist_eq_norm, dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (g - f) (projIcc (-1) 1 hle x)
  let Φ : C(Icc (-1 : ℝ) 1, ℝ) → Lp ℝ 1 E.G := fun f =>
    BoundedContinuousFunction.toLp 1 E.G ℝ (ext f)
  have hΦ_cont : Continuous Φ :=
    (BoundedContinuousFunction.toLp 1 E.G ℝ).continuous.comp hext_cont
  have hΦ_dense : DenseRange Φ := by
    have hd := BoundedContinuousFunction.toLp_denseRange (E := ℝ) (μ := E.G) (p := 1) ℝ (by norm_num)
    refine hd.mono ?_
    rintro _ ⟨g, rfl⟩
    let g_res : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x => g x.1, g.continuous.comp continuous_subtype_val⟩
    refine ⟨g_res, ?_⟩
    change BoundedContinuousFunction.toLp 1 E.G ℝ (ext g_res) = BoundedContinuousFunction.toLp 1 E.G ℝ g
    ext1
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 1 E.G ℝ (ext g_res),
      BoundedContinuousFunction.coeFn_toLp 1 E.G ℝ g,
      ae_mem_stateSpace E hE] with x h1 h2 hx
    rw [h1, h2]
    change (ext g_res) x = g x
    simp [ext, g_res, projIcc_of_mem hle hx]
  exact hΦ_dense.separableSpace hΦ_cont

private lemma lp1_integrable (E : Env) [IsFiniteMeasure E.G] (g : Lp ℝ 1 E.G) :
    Integrable (g : ℝ → ℝ) E.G :=
  (Lp.memLp g).integrable le_rfl

private lemma lp1_norm_eq (E : Env) [IsFiniteMeasure E.G] (g : Lp ℝ 1 E.G) :
    ‖g‖ = ∫ θ, |g θ| ∂E.G := by
  have h := Lp.norm_def (E := ℝ) (p := 1) (μ := E.G) g
  rw [h, eLpNorm_one_eq_lintegral_enorm]
  have h_nn : ∀ᵐ θ ∂E.G, 0 ≤ |g θ| := Filter.Eventually.of_forall fun _ => abs_nonneg _
  have h_int : Integrable (fun θ => |g θ|) E.G := (lp1_integrable E g).abs
  rw [integral_eq_lintegral_of_nonneg_ae h_nn h_int.aestronglyMeasurable]
  simp only [Real.enorm_eq_ofReal_abs]

private lemma lp1_mul_proposal_integrable (E : Env) (hE : E.Standing)
    (g : Lp ℝ 1 E.G) {ω : ℝ → ℝ} (hω : IsProposalRule ω) :
    Integrable (fun θ => g θ * ω θ) E.G := by
  have := hE.G_prob
  have h_bdd : Integrable (fun θ => ω θ * g θ) E.G := by
    refine (lp1_integrable E g).bdd_mul (c := 1) hω.1.aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (hω.2 θ).1]
    exact (hω.2 θ).2
  simpa only [mul_comm] using h_bdd

private lemma abs_integral_mul_proposal_le (E : Env) (hE : E.Standing)
    (g : Lp ℝ 1 E.G) {ω : ℝ → ℝ} (hω : IsProposalRule ω) :
    |∫ θ, g θ * ω θ ∂E.G| ≤ ‖g‖ := by
  have := hE.G_prob
  calc |∫ θ, g θ * ω θ ∂E.G|
      ≤ ∫ θ, |g θ * ω θ| ∂E.G := abs_integral_le_integral_abs
    _ ≤ ∫ θ, |g θ| ∂E.G := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (lp1_integrable E g).abs (Filter.Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (hω.2 θ).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hω.2 θ).2
    _ = ‖g‖ := (lp1_norm_eq E g).symm

private lemma indicator_iUnion_tendsto_lp1 (E : Env) [IsFiniteMeasure E.G]
    (f : ℕ → Set ℝ) (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ i ∈ Finset.range N, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ))
      Filter.atTop
      (𝓝 (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_sum_lim : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, E.G (f i))
      Filter.atTop (𝓝 (E.G (⋃ i, f i))) := by
    rw [measure_iUnion hdisj hf]
    exact ENNReal.summable.hasSum.tendsto_sum_nat
  have h_real_lim : Filter.Tendsto (fun N : ℕ => E.G.real (⋃ i, f i) - ∑ i ∈ Finset.range N, E.G.real (f i))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, E.G.real (f i))
        Filter.atTop (𝓝 (E.G.real (⋃ i, f i))) := by
      have h_eq : (fun N : ℕ => ∑ i ∈ Finset.range N, E.G.real (f i)) =
          fun N : ℕ => (∑ i ∈ Finset.range N, E.G (f i)).toReal := by
        ext N
        rw [ENNReal.toReal_sum (fun i _ => measure_ne_top E.G _)]
        rfl
      rw [h_eq]
      exact (ENNReal.continuousAt_toReal (measure_ne_top E.G _)).tendsto.comp h_sum_lim
    simpa using (tendsto_const_nhds (x := E.G.real (⋃ i, f i))).sub h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_real_lim ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, lp1_norm_eq E]
  have h_ae_eq : ∀ᵐ θ ∂E.G,
      |(∑ i ∈ Finset.range n, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ) -
        indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ)) θ| =
      (⋃ i, f i).indicator (fun _ => (1 : ℝ)) θ -
        ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) θ := by
    have h_coe_u : ∀ᵐ θ ∂E.G,
        (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ)) θ =
        (⋃ i, f i).indicator (fun _ => (1 : ℝ)) θ := indicatorConstLp_coeFn
    have h_coe_f : ∀ i, ∀ᵐ θ ∂E.G,
        (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) θ =
        (f i).indicator (fun _ => (1 : ℝ)) θ := fun i => indicatorConstLp_coeFn
    have h_coe_all : ∀ᵐ θ ∂E.G, ∀ i,
        (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) θ =
        (f i).indicator (fun _ => (1 : ℝ)) θ := ae_all_iff.mpr h_coe_f
    have h_sub_coe : ∀ᵐ θ ∂E.G,
        ((∑ i ∈ Finset.range n, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) -
          indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ)) θ =
        (∑ i ∈ Finset.range n, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) θ -
          (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ)) θ :=
      Lp.coeFn_sub _ _
    have h_sum_coe : ∀ m : ℕ, ∀ᵐ θ ∂E.G,
        (∑ i ∈ Finset.range m, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) θ =
        ∑ i ∈ Finset.range m, (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) θ := by
      intro m
      induction m with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℝ 1 E.G] with θ h0
        rw [Finset.range_zero, Finset.sum_empty]
        exact h0
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        filter_upwards [ih, Lp.coeFn_add
          (∑ i ∈ Finset.range k, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ))
          (indicatorConstLp 1 (hf k) (measure_ne_top E.G (f k)) (1 : ℝ))] with θ hih hadd
        rw [hadd, Pi.add_apply, hih]
    filter_upwards [h_coe_u, h_coe_all, h_sub_coe, h_sum_coe n] with θ hu hall hsub hsum
    rw [hsub, hsum, hu]
    simp_rw [hall]
    have h_le : ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) θ ≤
        (⋃ i, f i).indicator (fun _ => (1 : ℝ)) θ := by
      by_cases hθ : ∃ i ∈ Finset.range n, θ ∈ f i
      · obtain ⟨i₀, hi₀, hθi₀⟩ := hθ
        have h_eq_sum : ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) θ = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hθi₀]
          · intro j _ hne
            have hnot : θ ∉ f j := fun hj => (hdisj hne).le_bot ⟨hj, hθi₀⟩
            simp [hnot]
          · intro hnot; exact absurd hi₀ hnot
        have h_mem_u : θ ∈ ⋃ i, f i := mem_iUnion.mpr ⟨i₀, hθi₀⟩
        rw [h_eq_sum, indicator_of_mem h_mem_u]
      · push Not at hθ
        have h_zero : ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) θ = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [hθ i hi]
        rw [h_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le)]
  rw [integral_congr_ae h_ae_eq]
  have h_int_u : Integrable ((⋃ i, f i).indicator (fun _ => (1 : ℝ))) E.G :=
    (integrable_const (1 : ℝ)).indicator (MeasurableSet.iUnion hf)
  have h_int_s : Integrable (fun θ => ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) θ) E.G :=
    integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hf i)
  rw [integral_sub h_int_u h_int_s, integral_indicator (MeasurableSet.iUnion hf),
    setIntegral_const, smul_eq_mul, mul_one,
    integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hf i)]
  have h_eq_sum : ∑ i ∈ Finset.range n, ∫ θ, (f i).indicator (fun _ => (1 : ℝ)) θ ∂E.G =
      ∑ i ∈ Finset.range n, E.G.real (f i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (hf i), setIntegral_const, smul_eq_mul, mul_one]
  rw [h_eq_sum]
  have hn' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hn'
  · exact hn'
  · have h_le_m : ∑ i ∈ Finset.range n, E.G (f i) ≤ E.G (⋃ i, f i) := by
      rw [← measure_biUnion_finset (fun i _ j _ h => hdisj h) (fun i _ => hf i)]
      exact measure_mono (iUnion₂_subset fun i _ => subset_iUnion f i)
    have h_toReal := ENNReal.toReal_mono (measure_ne_top E.G _) h_le_m
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top E.G _)] at h_toReal
    exact sub_nonneg.mpr h_toReal

private lemma weak_star_subseq (E : Env) (hE : E.Standing)
    (ω : ℕ → ℝ → ℝ) (hω : ∀ n, IsProposalRule (ω n)) :
    ∃ (σ : ℕ → ℕ) (ω_lim : ℝ → ℝ), StrictMono σ ∧ IsProposalRule ω_lim ∧
      ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ θ ∈ stateSpace, |f θ| ≤ C) →
        Filter.Tendsto (fun n => ∫ θ in stateSpace, f θ * ω (σ n) θ ∂E.G)
          Filter.atTop (𝓝 (∫ θ in stateSpace, f θ * ω_lim θ ∂E.G)) := by
  haveI := hE.G_prob
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 1 E.G) := lp1_separable E hE
  let d : ℕ → Lp ℝ 1 E.G := TopologicalSpace.denseSeq (Lp ℝ 1 E.G)
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 E.G)
  let B : ℕ → Set ℝ := fun k => Icc (-(‖d k‖ + 1)) (‖d k‖ + 1)
  have hB_compact : ∀ k, CompactSpace (B k) := fun k => isCompact_iff_compactSpace.mp isCompact_Icc
  let X := ∀ k : ℕ, B k
  haveI : ∀ k, CompactSpace (B k) := hB_compact
  have hF_mem : ∀ n k, (∫ θ, (d k) θ * ω n θ ∂E.G) ∈ B k := by
    intro n k
    have hle := abs_integral_mul_proposal_le E hE (d k) (hω n)
    rw [abs_le] at hle
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  let F : ℕ → X := fun n k => ⟨∫ θ, (d k) θ * ω n θ ∂E.G, hF_mem n k⟩
  obtain ⟨limX, _, σ, hσ, hF_lim⟩ := isCompact_univ.tendsto_subseq (x := F) (fun _ => mem_univ _)
  have h_dense_lim : ∀ k : ℕ,
      Filter.Tendsto (fun n => ∫ θ, (d k) θ * ω (σ n) θ ∂E.G) Filter.atTop (𝓝 (limX k : ℝ)) := by
    intro k
    have h1 := ((continuous_apply k).tendsto limX).comp hF_lim
    exact (continuous_subtype_val.tendsto (limX k)).comp h1
  have h_cauchy : ∀ g : Lp ℝ 1 E.G,
      CauchySeq (fun n => ∫ θ, g θ * ω (σ n) θ ∂E.G) := by
    intro g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := hd_dense.exists_dist_lt g (by positivity : (0 : ℝ) < ε / 3)
    have h_diff_lt : ∀ n, |∫ θ, g θ * ω (σ n) θ ∂E.G - ∫ θ, (d k) θ * ω (σ n) θ ∂E.G| < ε / 3 := by
      intro n
      have h_int1 := lp1_mul_proposal_integrable E hE g (hω (σ n))
      have h_int2 := lp1_mul_proposal_integrable E hE (d k) (hω (σ n))
      rw [← integral_sub h_int1 h_int2]
      have h_ae : ∀ᵐ θ ∂E.G, g θ * ω (σ n) θ - (d k) θ * ω (σ n) θ =
          (g - d k) θ * ω (σ n) θ := by
        filter_upwards [Lp.coeFn_sub g (d k)] with θ hsub
        rw [hsub, Pi.sub_apply, sub_mul]
      rw [integral_congr_ae h_ae]
      refine lt_of_le_of_lt (abs_integral_mul_proposal_le E hE (g - d k) (hω (σ n))) ?_
      rw [← dist_eq_norm]
      exact hk
    have hc := (h_dense_lim k).cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [Real.dist_eq] at hmn ⊢
    have h_dn := h_diff_lt n
    rw [abs_sub_comm] at h_dn
    calc |∫ θ, g θ * ω (σ m) θ ∂E.G - ∫ θ, g θ * ω (σ n) θ ∂E.G|
        ≤ |∫ θ, g θ * ω (σ m) θ ∂E.G - ∫ θ, (d k) θ * ω (σ m) θ ∂E.G| +
          |∫ θ, (d k) θ * ω (σ m) θ ∂E.G - ∫ θ, g θ * ω (σ n) θ ∂E.G| := by
            have := abs_add_le
              (∫ θ, g θ * ω (σ m) θ ∂E.G - ∫ θ, (d k) θ * ω (σ m) θ ∂E.G)
              (∫ θ, (d k) θ * ω (σ m) θ ∂E.G - ∫ θ, g θ * ω (σ n) θ ∂E.G)
            simpa [sub_add_sub_cancel] using this
      _ ≤ |∫ θ, g θ * ω (σ m) θ ∂E.G - ∫ θ, (d k) θ * ω (σ m) θ ∂E.G| +
          (|∫ θ, (d k) θ * ω (σ m) θ ∂E.G - ∫ θ, (d k) θ * ω (σ n) θ ∂E.G| +
          |∫ θ, (d k) θ * ω (σ n) θ ∂E.G - ∫ θ, g θ * ω (σ n) θ ∂E.G|) := by
            gcongr
            have := abs_add_le
              (∫ θ, (d k) θ * ω (σ m) θ ∂E.G - ∫ θ, (d k) θ * ω (σ n) θ ∂E.G)
              (∫ θ, (d k) θ * ω (σ n) θ ∂E.G - ∫ θ, g θ * ω (σ n) θ ∂E.G)
            simpa [sub_add_sub_cancel] using this
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (h_diff_lt m) (add_lt_add hmn h_dn)
      _ = ε := by ring
  let L : Lp ℝ 1 E.G → ℝ := fun g => limUnder Filter.atTop (fun n => ∫ θ, g θ * ω (σ n) θ ∂E.G)
  have hL_tendsto : ∀ g : Lp ℝ 1 E.G,
      Filter.Tendsto (fun n => ∫ θ, g θ * ω (σ n) θ ∂E.G) Filter.atTop (𝓝 (L g)) := fun g =>
    (h_cauchy g).tendsto_limUnder
  have hL_add : ∀ g₁ g₂ : Lp ℝ 1 E.G, L (g₁ + g₂) = L g₁ + L g₂ := by
    intro g₁ g₂
    have h_eq : (fun n => ∫ θ, (g₁ + g₂) θ * ω (σ n) θ ∂E.G) =
        fun n => (∫ θ, g₁ θ * ω (σ n) θ ∂E.G) + (∫ θ, g₂ θ * ω (σ n) θ ∂E.G) := by
      ext n
      have h_ae : ∀ᵐ θ ∂E.G, (g₁ + g₂) θ * ω (σ n) θ = g₁ θ * ω (σ n) θ + g₂ θ * ω (σ n) θ := by
        filter_upwards [Lp.coeFn_add g₁ g₂] with θ hadd
        rw [hadd, Pi.add_apply, add_mul]
      rw [integral_congr_ae h_ae, integral_add
        (lp1_mul_proposal_integrable E hE g₁ (hω (σ n)))
        (lp1_mul_proposal_integrable E hE g₂ (hω (σ n)))]
    have h1 := hL_tendsto (g₁ + g₂)
    rw [h_eq] at h1
    exact tendsto_nhds_unique h1 ((hL_tendsto g₁).add (hL_tendsto g₂))
  have hL_smul : ∀ (c : ℝ) (g : Lp ℝ 1 E.G), L (c • g) = c * L g := by
    intro c g
    have h_eq : (fun n => ∫ θ, (c • g) θ * ω (σ n) θ ∂E.G) =
        fun n => c * ∫ θ, g θ * ω (σ n) θ ∂E.G := by
      ext n
      have h_ae : ∀ᵐ θ ∂E.G, (c • g) θ * ω (σ n) θ = c * (g θ * ω (σ n) θ) := by
        filter_upwards [Lp.coeFn_smul c g] with θ hsmul
        rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae h_ae, integral_const_mul]
    have h1 := hL_tendsto (c • g)
    rw [h_eq] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hL_tendsto g))
  have hL_sub : ∀ g₁ g₂ : Lp ℝ 1 E.G, L (g₁ - g₂) = L g₁ - L g₂ := by
    intro g₁ g₂
    rw [sub_eq_add_neg, ← neg_one_smul ℝ g₂, hL_add, hL_smul, neg_one_mul, ← sub_eq_add_neg]
  have hL_abs_le : ∀ g : Lp ℝ 1 E.G, |L g| ≤ ‖g‖ := by
    intro g
    refine le_of_tendsto (hL_tendsto g).abs (Filter.Eventually.of_forall fun n => ?_)
    exact abs_integral_mul_proposal_le E hE g (hω (σ n))
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {g'} hg' => ?_⟩
    rw [Real.dist_eq, ← hL_sub g' g]
    exact lt_of_le_of_lt (hL_abs_le (g' - g)) (by simpa [dist_eq_norm] using hg')
  have hL_ind_bounds : ∀ {S : Set ℝ} (hS : MeasurableSet S),
      0 ≤ L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) ∧
        L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) ≤ E.G.real S := by
    intro S hS
    have h_step : ∀ n,
        0 ≤ ∫ θ, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω (σ n) θ ∂E.G ∧
        ∫ θ, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω (σ n) θ ∂E.G ≤ E.G.real S := by
      intro n
      have h_int_ind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ) E.G :=
        (integrable_const (1 : ℝ)).indicator hS
      have h_eq : ∫ θ, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω (σ n) θ ∂E.G =
          ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * ω (σ n) θ ∂E.G := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ))] with θ hcoe
        rw [hcoe]
      rw [h_eq]
      constructor
      · refine integral_nonneg_of_ae ?_
        filter_upwards with θ
        exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) ((hω (σ n)).2 θ).1
      · have h_rhs : E.G.real S = ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ ∂E.G := by
          rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
        rw [h_rhs]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => ?_) h_int_ind
          (Filter.Eventually.of_forall fun θ => ?_)
        · exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) ((hω (σ n)).2 θ).1
        · exact mul_le_of_le_one_right (indicator_nonneg (fun _ _ => zero_le_one) _) ((hω (σ n)).2 θ).2
    exact ⟨ge_of_tendsto (hL_tendsto _) (Filter.Eventually.of_forall fun n => (h_step n).1),
      le_of_tendsto (hL_tendsto _) (Filter.Eventually.of_forall fun n => (h_step n).2)⟩
  let m : ∀ S : Set ℝ, MeasurableSet S → ℝ≥0∞ := fun S hS =>
    ENNReal.ofReal (L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)))
  have hm_empty : m ∅ MeasurableSet.empty = 0 := by
    have h0 : indicatorConstLp 1 MeasurableSet.empty (measure_ne_top E.G ∅) (1 : ℝ) = 0 := by
      ext1
      filter_upwards [indicatorConstLp_coeFn (p := 1) (s := ∅) (hs := MeasurableSet.empty) (hμs := measure_ne_top E.G ∅) (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 E.G] with θ h1 h2
      rw [h1, h2]
      simp
    simp only [m, h0]
    have hL0 : L 0 = 0 := by
      have := hL_smul (0 : ℝ) (0 : Lp ℝ 1 E.G)
      simpa using this
    rw [hL0, ENNReal.ofReal_zero]
  have hm_iUnion : ∀ (f : ℕ → Set ℝ) (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (fun i j => Disjoint (f i) (f j)) → m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hdisj
    have h_lp_tend := indicator_iUnion_tendsto_lp1 E f hf hdisj
    have h_L_tend := (hL_cont.tendsto _).comp h_lp_tend
    have h_sum_eq : ∀ N : ℕ,
        L (∑ i ∈ Finset.range N, indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) =
        ∑ i ∈ Finset.range N, L (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have := hL_smul (0 : ℝ) (0 : Lp ℝ 1 E.G)
        simpa using this
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hL_add, ih]
    have h_real_tend : Filter.Tendsto
        (fun N : ℕ => ∑ i ∈ Finset.range N, L (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)))
        Filter.atTop (𝓝 (L (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top E.G (⋃ i, f i)) (1 : ℝ)))) := by
      simpa only [Function.comp_def, h_sum_eq] using h_L_tend
    have h_enn_tend : Filter.Tendsto
        (fun N : ℕ => ∑ i ∈ Finset.range N, m (f i) (hf i))
        Filter.atTop (𝓝 (m (⋃ i, f i) (MeasurableSet.iUnion hf))) := by
      have h_ofReal := (ENNReal.continuous_ofReal.tendsto _).comp h_real_tend
      have h_eq_fn : (fun N : ℕ => ENNReal.ofReal (∑ i ∈ Finset.range N, L (indicatorConstLp 1 (hf i) (measure_ne_top E.G (f i)) (1 : ℝ)))) =
          fun N : ℕ => ∑ i ∈ Finset.range N, m (f i) (hf i) := by
        ext N
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hL_ind_bounds (hf i)).1)]
      simpa only [Function.comp_def, h_eq_fn] using h_ofReal
    exact tendsto_nhds_unique h_enn_tend (ENNReal.tendsto_nat_tsum (fun i => m (f i) (hf i)))
  let μs : Measure ℝ := Measure.ofMeasurable m hm_empty hm_iUnion
  have hμs_le : μs ≤ E.G := by
    rw [Measure.le_iff]
    intro S hS
    dsimp only [μs]
    rw [Measure.ofMeasurable_apply (hs := hS)]
    change ENNReal.ofReal (L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ))) ≤ E.G S
    calc ENNReal.ofReal (L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)))
        ≤ ENNReal.ofReal (E.G.real S) := ENNReal.ofReal_le_ofReal (hL_ind_bounds hS).2
      _ = E.G S := ENNReal.ofReal_toReal (measure_ne_top E.G S)
  have hμs_ac : μs ≪ E.G := Measure.absolutelyContinuous_of_le hμs_le
  haveI : IsFiniteMeasure μs := isFiniteMeasure_of_le E.G hμs_le
  have h_rn : E.G.withDensity (μs.rnDeriv E.G) = μs := Measure.withDensity_rnDeriv_eq μs E.G hμs_ac
  have h_rn_le_one : ∀ᵐ θ ∂E.G, μs.rnDeriv E.G θ ≤ 1 := by
    have h_step : ∀ n : ℕ, E.G {θ | (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μs.rnDeriv E.G θ} = 0 := by
      intro n
      let c : ℝ≥0∞ := 1 + 1 / ((n : ℝ≥0∞) + 1)
      let Sn := {θ | c ≤ μs.rnDeriv E.G θ}
      have hSn : MeasurableSet Sn := measurableSet_le measurable_const (μs.measurable_rnDeriv E.G)
      have h_mul_le : c * E.G Sn ≤ E.G Sn := by
        have h1 : c * E.G Sn = ∫⁻ _ in Sn, c ∂E.G := by
          rw [setLIntegral_const]
        have h2 : ∫⁻ _ in Sn, c ∂E.G ≤ ∫⁻ θ in Sn, μs.rnDeriv E.G θ ∂E.G :=
          setLIntegral_mono' hSn fun θ hθ => hθ
        have h3 : ∫⁻ θ in Sn, μs.rnDeriv E.G θ ∂E.G = μs Sn := by
          have := withDensity_apply (μ := E.G) (μs.rnDeriv E.G) hSn
          rw [h_rn] at this
          exact this.symm
        exact h1.trans_le (h2.trans (h3.trans_le (hμs_le Sn)))
      by_contra h_ne
      have hc_gt : (1 : ℝ≥0∞) < c := by
        have h_pos : (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) := by
          rw [one_div, ENNReal.inv_pos]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
        simpa [c] using ENNReal.lt_add_right ENNReal.one_ne_top h_pos.ne'
      have h_lt := ENNReal.mul_lt_mul_right h_ne (measure_ne_top E.G Sn) hc_gt
      rw [mul_one, mul_comm (E.G Sn) c] at h_lt
      exact absurd h_mul_le (not_le_of_gt h_lt)
    have h_ae_sub : ∀ᵐ θ ∂E.G, ∀ n : ℕ, ¬ ((1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μs.rnDeriv E.G θ) :=
      ae_all_iff.mpr fun n => by
        rw [eventually_iff, mem_ae_iff]
        simpa [Set.compl_ofPred] using h_step n
    filter_upwards [h_ae_sub] with θ hθ
    by_contra h_gt
    rw [not_le] at h_gt
    by_cases htop : μs.rnDeriv E.G θ = ⊤
    · exact (hθ 0) (by rw [htop]; exact le_top)
    · have h_pos : 0 < (μs.rnDeriv E.G θ).toReal - 1 := by
        have h1 : (1 : ℝ) < (μs.rnDeriv E.G θ).toReal := by
          have := ENNReal.toReal_strict_mono htop h_gt
          simpa using this
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_pos
      have hn' : 1 + 1 / ((n : ℝ) + 1) ≤ (μs.rnDeriv E.G θ).toReal := by linarith
      have h_enn : (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μs.rnDeriv E.G θ := by
        calc (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1)
            = ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (μs.rnDeriv E.G θ).toReal := ENNReal.ofReal_le_ofReal hn'
          _ = μs.rnDeriv E.G θ := ENNReal.ofReal_toReal htop
      exact (hθ n) h_enn
  let ω_lim : ℝ → ℝ := stateSpace.indicator (fun θ => min 1 (μs.rnDeriv E.G θ).toReal)
  have hω_lim : IsProposalRule ω_lim := by
    refine ⟨?_, fun θ => ?_⟩
    · refine Measurable.indicator ?_ measurableSet_stateSpace
      exact measurable_const.min (μs.measurable_rnDeriv E.G).ennreal_toReal
    · by_cases hθ : θ ∈ stateSpace
      · simp only [ω_lim, indicator_of_mem hθ]
        exact ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
      · simp only [ω_lim, indicator_of_notMem hθ]
        exact ⟨le_rfl, zero_le_one⟩
  have h_ae_ω : ∀ᵐ θ ∂E.G, ENNReal.ofReal (ω_lim θ) = μs.rnDeriv E.G θ := by
    filter_upwards [ae_mem_stateSpace E hE, h_rn_le_one] with θ hθ hle
    have h_eq : ω_lim θ = (μs.rnDeriv E.G θ).toReal := by
      simp only [ω_lim, indicator_of_mem hθ]
      exact min_eq_right (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle))
    rw [h_eq, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]
  let L' : Lp ℝ 1 E.G → ℝ := fun g => ∫ θ, g θ * ω_lim θ ∂E.G
  have hL'_cont : Continuous L' := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {g'} hg' => ?_⟩
    have h_sub : L' g' - L' g = L' (g' - g) := by
      dsimp [L']
      rw [← integral_sub (lp1_mul_proposal_integrable E hE g' hω_lim)
        (lp1_mul_proposal_integrable E hE g hω_lim)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g' g] with θ hsub
      rw [← sub_mul]
      exact congrArg (· * ω_lim θ) hsub.symm
    rw [Real.dist_eq, h_sub]
    exact lt_of_le_of_lt (abs_integral_mul_proposal_le E hE (g' - g) hω_lim)
      (by simpa [dist_eq_norm] using hg')
  have hL_eq_L' : ∀ g : Lp ℝ 1 E.G, L g = L' g := by
    intro g
    refine Lp.induction (E := ℝ) (p := 1) (μ := E.G) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (motive := fun g => L g = L' g) ?_ ?_ ?_ g
    · intro c S hS hGS
      change L (indicatorConstLp 1 hS hGS.ne c) = L' (indicatorConstLp 1 hS hGS.ne c)
      have h_scale : indicatorConstLp 1 hS hGS.ne c = c • indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ) := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := hGS.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ))] with θ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hθ : θ ∈ S <;> simp [hθ]
      have hL_ind : L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) =
          L' (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) := by
        have h_lhs : L (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) = (μs S).toReal := by
          dsimp only [μs]
          rw [Measure.ofMeasurable_apply (hs := hS)]
          exact (ENNReal.toReal_ofReal (hL_ind_bounds hS).1).symm
        have h_rhs : L' (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) = (μs S).toReal := by
          dsimp [L']
          have h_ae1 : ∀ᵐ θ ∂E.G, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω_lim θ =
              S.indicator ω_lim θ := by
            filter_upwards [indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ))] with θ hcoe
            rw [hcoe]
            by_cases hθ : θ ∈ S <;> simp [hθ]
          rw [integral_congr_ae h_ae1, integral_indicator hS]
          have h_nn : ∀ᵐ θ ∂(E.G.restrict S), 0 ≤ ω_lim θ :=
            Filter.Eventually.of_forall fun θ => (hω_lim.2 θ).1
          have h_int_lim : Integrable ω_lim (E.G.restrict S) :=
            (integrable_of_bounded_on_stateSpace E hE hω_lim.1 ⟨1, fun θ _ => by
              rw [abs_of_nonneg (hω_lim.2 θ).1]; exact (hω_lim.2 θ).2⟩).integrableOn
          rw [integral_eq_lintegral_of_nonneg_ae h_nn h_int_lim.aestronglyMeasurable]
          have h_ae_res : ∀ᵐ θ ∂(E.G.restrict S), ENNReal.ofReal (ω_lim θ) = μs.rnDeriv E.G θ :=
            ae_restrict_of_ae h_ae_ω
          rw [lintegral_congr_ae h_ae_res]
          have := withDensity_apply (μ := E.G) (μs.rnDeriv E.G) hS
          rw [h_rn] at this
          rw [this]
        rw [h_lhs, h_rhs]
      have hL'_smul : L' (c • indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) =
          c * L' (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) := by
        dsimp [L']
        have h_ae : ∀ᵐ θ ∂E.G, (c • indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω_lim θ =
            c * ((indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω_lim θ) := by
          filter_upwards [Lp.coeFn_smul c (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ))] with θ hsmul
          rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae h_ae, integral_const_mul]
      rw [h_scale, hL_smul, hL'_smul, hL_ind]
    · intro f g hf_mem hg_mem _ hf hg
      have hL'_add : L' (hf_mem.toLp f + hg_mem.toLp g) = L' (hf_mem.toLp f) + L' (hg_mem.toLp g) := by
        dsimp only [L']
        rw [← integral_add
          (lp1_mul_proposal_integrable E hE (hf_mem.toLp f) hω_lim)
          (lp1_mul_proposal_integrable E hE (hg_mem.toLp g) hω_lim)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (hf_mem.toLp f) (hg_mem.toLp g)] with θ hadd
        rw [← add_mul]
        exact congrArg (· * ω_lim θ) hadd
      rw [hL_add, hL'_add, hf, hg]
    · exact isClosed_eq hL_cont hL'_cont
  refine ⟨σ, ω_lim, hσ, hω_lim, fun f hf_meas hf_bdd => ?_⟩
  obtain ⟨C, hC⟩ := hf_bdd
  let f₀ : ℝ → ℝ := stateSpace.indicator f
  have hf₀_meas : Measurable f₀ := hf_meas.indicator measurableSet_stateSpace
  have hf₀_memLp : MemLp f₀ 1 E.G := by
    refine MemLp.of_bound hf₀_meas.aestronglyMeasurable (max C 0) ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]
    by_cases hθ : θ ∈ stateSpace
    · simp only [f₀, indicator_of_mem hθ]
      exact (hC θ hθ).trans (le_max_left _ _)
    · simp only [f₀, indicator_of_notMem hθ, abs_zero]
      exact le_max_right _ _
  let g : Lp ℝ 1 E.G := hf₀_memLp.toLp f₀
  have hg_coe : ∀ᵐ θ ∂E.G, g θ = f₀ θ := hf₀_memLp.coeFn_toLp
  have h_lim_g : Filter.Tendsto (fun n => ∫ θ, g θ * ω (σ n) θ ∂E.G) Filter.atTop (𝓝 (L' g)) := by
    rw [← hL_eq_L' g]
    exact hL_tendsto g
  have h_eq_seq : (fun n => ∫ θ in stateSpace, f θ * ω (σ n) θ ∂E.G) =
      (fun n => ∫ θ, g θ * ω (σ n) θ ∂E.G) := by
    ext n
    have h_ae : ∀ᵐ θ ∂E.G, f₀ θ * ω (σ n) θ = g θ * ω (σ n) θ := by
      filter_upwards [hg_coe] with θ hθ
      rw [hθ]
    have h_int : Integrable (fun θ => f₀ θ * ω (σ n) θ) E.G := by
      refine integrable_of_bounded_on_stateSpace E hE (hf₀_meas.mul (hω (σ n)).1) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul, abs_of_nonneg ((hω (σ n)).2 θ).1]
      calc |f₀ θ| * ω (σ n) θ ≤ |f₀ θ| * 1 := mul_le_mul_of_nonneg_left ((hω (σ n)).2 θ).2 (abs_nonneg _)
        _ = |f θ| := by simp [f₀, hθ]
        _ ≤ C := hC θ hθ
        _ ≤ max C 0 := le_max_left _ _
    rw [← integral_congr_ae h_ae, ← integral_stateSpace_eq_integral E hE h_int]
    refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
    simp [f₀, hθ]
  have h_eq_lim : ∫ θ in stateSpace, f θ * ω_lim θ ∂E.G = L' g := by
    have h_ae : ∀ᵐ θ ∂E.G, f₀ θ * ω_lim θ = g θ * ω_lim θ := by
      filter_upwards [hg_coe] with θ hθ
      rw [hθ]
    have h_int : Integrable (fun θ => f₀ θ * ω_lim θ) E.G := by
      refine integrable_of_bounded_on_stateSpace E hE (hf₀_meas.mul hω_lim.1) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul, abs_of_nonneg (hω_lim.2 θ).1]
      calc |f₀ θ| * ω_lim θ ≤ |f₀ θ| * 1 := mul_le_mul_of_nonneg_left (hω_lim.2 θ).2 (abs_nonneg _)
        _ = |f θ| := by simp [f₀, hθ]
        _ ≤ C := hC θ hθ
        _ ≤ max C 0 := le_max_left _ _
    dsimp [L']
    rw [← integral_congr_ae h_ae, ← integral_stateSpace_eq_integral E hE h_int]
    refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
    simp [f₀, hθ]
  rw [h_eq_seq, h_eq_lim]
  exact h_lim_g

/-! ### Neyman-Pearson bang-bang purification and `(P*)` dominance -/

private lemma noAtoms_of_absCont_volume {G : Measure ℝ} (hG : G ≪ volume) :
    NullSingletonClass G := by
  refine ⟨fun x => hG ?_⟩
  simp

private lemma continuous_real_Iic {G : Measure ℝ} [IsFiniteMeasure G] [NullSingletonClass G] :
    Continuous (fun t : ℝ => G.real (Iic t)) := by
  have hmono : Monotone (fun t : ℝ => G.real (Iic t)) :=
    fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  rw [continuous_iff_continuousAt]
  intro t₀
  have hr : Filter.Tendsto (fun n : ℕ => G.real (Iic (t₀ + 1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (G.real (Iic t₀))) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top G _)).comp ?_
    have h_inter : Iic t₀ = ⋂ n : ℕ, Iic (t₀ + 1 / (n + 1 : ℝ)) := by
      ext x
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun h n => by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], fun h => ?_⟩
      have hlim : Filter.Tendsto (fun n : ℕ => t₀ + 1 / (n + 1 : ℝ)) Filter.atTop (𝓝 (t₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall h)
    rw [h_inter]
    exact tendsto_measure_iInter_atTop (fun _ => nullMeasurableSet_Iic)
      (fun _ _ hmn => Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top G _⟩
  have hl : Filter.Tendsto (fun n : ℕ => G.real (Iic (t₀ - 1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (G.real (Iic t₀))) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top G _)).comp ?_
    have h_eq : G (Iic t₀) = G (Iio t₀) := by
      refine le_antisymm ?_ (measure_mono Iio_subset_Iic_self)
      calc G (Iic t₀) ≤ G (Iio t₀ ∪ {t₀}) := measure_mono (fun x (hx : x ≤ t₀) => hx.lt_or_eq)
        _ ≤ G (Iio t₀) + G {t₀} := measure_union_le _ _
        _ = G (Iio t₀) := by simp [measure_singleton]
    have h_union : Iio t₀ = ⋃ n : ℕ, Iic (t₀ - 1 / (n + 1 : ℝ)) := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [h_eq, h_union]
    exact tendsto_measure_iUnion_atTop (fun _ _ hmn => Iic_subset_Iic.mpr (by gcongr))
  refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
  · dsimp only [ContinuousWithinAt]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun t ht hdt => ?_⟩
    have ht' : t ≤ t₀ := le_of_lt ht
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')] at hdt
    have h1 := hmono (show t₀ - 1 / (N + 1 : ℝ) ≤ t by linarith)
    have h2 := hmono ht'
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hN'
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith
  · dsimp only [ContinuousWithinAt]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr ε hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun t ht hdt => ?_⟩
    have ht' : t₀ ≤ t := le_of_lt ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht')] at hdt
    have h1 := hmono ht'
    have h2 := hmono (show t ≤ t₀ + 1 / (N + 1 : ℝ) by linarith)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hN'
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith

private lemma exists_subset_integral_eq_zero {G : Measure ℝ} [IsFiniteMeasure G] [NullSingletonClass G]
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C)
    {X Y : Set ℝ} (hX_meas : MeasurableSet X) (hY_meas : MeasurableSet Y)
    (hX_sub : X ⊆ stateSpace) (hY_sub : Y ⊆ stateSpace) (hXY : Disjoint X Y)
    (h_opp : (∫ θ in X, v θ ∂G ≤ 0 ∧ 0 ≤ ∫ θ in X ∪ Y, v θ ∂G) ∨
             (∫ θ in X ∪ Y, v θ ∂G ≤ 0 ∧ 0 ≤ ∫ θ in X, v θ ∂G)) :
    ∃ A : Set ℝ, MeasurableSet A ∧ X ⊆ A ∧ A ⊆ X ∪ Y ∧ ∫ θ in A, v θ ∂G = 0 := by
  obtain ⟨C, hC⟩ := hv_bdd
  have hC_nn : 0 ≤ C := by
    have := hC 0 (by norm_num [stateSpace])
    linarith [abs_nonneg (v 0)]
  have hv_int : IntegrableOn v stateSpace G := integrableOn_stateSpace_of_bounded hv_meas ⟨C, hC⟩
  let g : ℝ → ℝ := fun t => ∫ θ in X ∪ (Y ∩ Iic t), v θ ∂G
  have hg_cont : Continuous g := by
    have h_cdf : Continuous (fun t : ℝ => G.real (Iic t)) := continuous_real_Iic
    refine Metric.continuous_iff.mpr fun t₀ ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp h_cdf t₀ (ε / (C + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun {t} ht => ?_⟩
    have hdiff : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ C * (G.real (Iic b) - G.real (Iic a)) := by
      intro a b hab
      have h_eq1 : g a = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic a, v θ ∂G :=
        setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
          (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
      have h_eq2 : g b = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic b, v θ ∂G :=
        setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
          (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
      have h_split : Y ∩ Iic b = (Y ∩ Iic a) ∪ (Y ∩ Ioc a b) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
        constructor
        · rintro ⟨hxY, hxb⟩
          rcases le_or_gt x a with hxa | hxa
          · exact Or.inl ⟨hxY, hxa⟩
          · exact Or.inr ⟨hxY, hxa, hxb⟩
        · rintro (⟨hxY, hxa⟩ | ⟨hxY, _, hxb⟩)
          · exact ⟨hxY, hxa.trans hab⟩
          · exact ⟨hxY, hxb⟩
      have h_disj : Disjoint (Y ∩ Iic a) (Y ∩ Ioc a b) := by
        rw [disjoint_left]
        rintro x ⟨_, hxa⟩ ⟨_, hxa', _⟩
        exact hxa'.not_ge hxa
      have h_eq3 : ∫ θ in Y ∩ Iic b, v θ ∂G =
          ∫ θ in Y ∩ Iic a, v θ ∂G + ∫ θ in Y ∩ Ioc a b, v θ ∂G := by
        rw [h_split]
        exact setIntegral_union h_disj (hY_meas.inter measurableSet_Ioc)
          (hv_int.mono_set (inter_subset_left.trans hY_sub))
          (hv_int.mono_set (inter_subset_left.trans hY_sub))
      rw [h_eq2, h_eq1, h_eq3]
      have hsub_eq : (∫ θ in X, v θ ∂G + (∫ θ in Y ∩ Iic a, v θ ∂G + ∫ θ in Y ∩ Ioc a b, v θ ∂G)) -
          (∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic a, v θ ∂G) = ∫ θ in Y ∩ Ioc a b, v θ ∂G := by ring
      rw [hsub_eq]
      have h_bound : ‖∫ θ in Y ∩ Ioc a b, v θ ∂G‖ ≤ C * G.real (Y ∩ Ioc a b) := by
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top G _) fun θ hθ => ?_
        rw [Real.norm_eq_abs]
        exact hC θ (hY_sub hθ.1)
      have h_mono : G.real (Y ∩ Ioc a b) ≤ G.real (Ioc a b) :=
        measureReal_mono inter_subset_right
      have h_ioc : G.real (Ioc a b) = G.real (Iic b) - G.real (Iic a) := by
        have h_u : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
        have h_d : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
        have := measureReal_union h_d measurableSet_Ioc (measure_ne_top G _) (measure_ne_top G _)
        rw [← h_u] at this
        linarith
      rw [Real.norm_eq_abs] at h_bound
      calc |∫ θ in Y ∩ Ioc a b, v θ ∂G| ≤ C * G.real (Y ∩ Ioc a b) := h_bound
        _ ≤ C * G.real (Ioc a b) := by gcongr
        _ = C * (G.real (Iic b) - G.real (Iic a)) := by rw [h_ioc]
    have h_cdf_bound := hδ t ht
    rw [Real.dist_eq] at h_cdf_bound ⊢
    rcases le_total t₀ t with hle | hle
    · have h1 := hdiff t₀ t hle
      have h2 : G.real (Iic t) - G.real (Iic t₀) ≤ |G.real (Iic t) - G.real (Iic t₀)| := le_abs_self _
      calc |g t - g t₀| ≤ C * (G.real (Iic t) - G.real (Iic t₀)) := h1
        _ ≤ C * |G.real (Iic t) - G.real (Iic t₀)| := by gcongr
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h_cdf_bound.le hC_nn
        _ < ε := by
          have : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
          rw [this]
          have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact mul_lt_of_lt_one_left hε this
    · have h1 := hdiff t t₀ hle
      rw [abs_sub_comm]
      have h2 : G.real (Iic t₀) - G.real (Iic t) ≤ |G.real (Iic t) - G.real (Iic t₀)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      calc |g t₀ - g t| ≤ C * (G.real (Iic t₀) - G.real (Iic t)) := h1
        _ ≤ C * |G.real (Iic t) - G.real (Iic t₀)| := by gcongr
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h_cdf_bound.le hC_nn
        _ < ε := by
          have : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
          rw [this]
          have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact mul_lt_of_lt_one_left hε this
  have hg_neg1 : g (-1) = ∫ θ in X, v θ ∂G := by
    have h_null : G (Y ∩ Iic (-1)) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (-1))
      have hx1 : -1 ≤ x := (hY_sub hx.1).1
      have hx2 : x ≤ -1 := hx.2
      exact mem_singleton_iff.mpr (le_antisymm hx2 hx1)
    have h_split : g (-1) = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic (-1), v θ ∂G :=
      setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
        (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
    rw [h_split, Measure.restrict_eq_zero.mpr h_null, integral_zero_measure, add_zero]
  have hg_pos1 : g 1 = ∫ θ in X ∪ Y, v θ ∂G := by
    have h_eq : Y ∩ Iic 1 = Y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, and_iff_left_iff_imp]
      intro hx
      exact (hY_sub hx).2
    dsimp only [g]
    rw [h_eq]
  have h0_mem : (0 : ℝ) ∈ Icc (g (-1)) (g 1) ∨ (0 : ℝ) ∈ Icc (g 1) (g (-1)) := by
    rw [hg_neg1, hg_pos1]
    rcases h_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨t, _, ht⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, g t = 0 := by
    rcases h0_mem with h0 | h0
    · exact intermediate_value_Icc (by norm_num) hg_cont.continuousOn h0
    · exact intermediate_value_Icc' (by norm_num) hg_cont.continuousOn h0
  refine ⟨X ∪ (Y ∩ Iic t), hX_meas.union (hY_meas.inter measurableSet_Iic),
    subset_union_left, union_subset subset_union_left (inter_subset_left.trans subset_union_right), ht⟩

private lemma neyman_pearson_bang_bang (E : Env) (hE : E.Standing)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C)
    {ω₀ : ℝ → ℝ} (hω₀ : IsProposalRule ω₀) (hω₀_v : 0 ≤ ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ stateSpace ∧
      0 ≤ ∫ θ in A, v θ ∂E.G ∧
      ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in A, E.u θ ∂E.G := by
  classical
  have : IsProbabilityMeasure E.G := hE.G_prob
  have : NullSingletonClass E.G := noAtoms_of_absCont_volume hE.G_density
  obtain ⟨hω₀_meas, hω₀_range⟩ := hω₀
  let u : ℝ → ℝ := E.u
  have hu_meas : Measurable u := hE.u_meas
  have hu_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |u θ| ≤ C := hE.u_bdd
  have hu_int : IntegrableOn u stateSpace E.G := integrableOn_stateSpace_of_bounded hu_meas hu_bdd
  have hv_int : IntegrableOn v stateSpace E.G := integrableOn_stateSpace_of_bounded hv_meas hv_bdd
  let S : ℝ → Set ℝ := fun η => {θ ∈ stateSpace | 0 ≤ u θ + η * v θ}
  let S_strict : ℝ → Set ℝ := fun η => {θ ∈ stateSpace | 0 < u θ + η * v θ}
  have hS_meas : ∀ η, MeasurableSet (S η) := fun η =>
    measurableSet_Icc.inter (measurableSet_le measurable_const (hu_meas.add (measurable_const.mul hv_meas)))
  have hSs_meas : ∀ η, MeasurableSet (S_strict η) := fun η =>
    measurableSet_Icc.inter (measurableSet_lt measurable_const (hu_meas.add (measurable_const.mul hv_meas)))
  let f : ℝ → ℝ := fun η => ∫ θ in S η, v θ ∂E.G
  by_cases hf0 : 0 ≤ f 0
  · refine ⟨S 0, hS_meas 0, fun _ h => h.1, hf0, ?_⟩
    have h_pw : ∀ θ ∈ stateSpace, u θ * ω₀ θ ≤ (S 0).indicator u θ := by
      intro θ hθ
      by_cases hθS : θ ∈ S 0
      · rw [indicator_of_mem hθS]
        have hu_nn : 0 ≤ u θ := by simpa [S, hθ] using hθS
        exact mul_le_of_le_one_right hu_nn (hω₀_range θ).2
      · rw [indicator_of_notMem hθS]
        have hu_neg : u θ < 0 := by
          by_contra h
          push Not at h
          exact hθS ⟨hθ, by linarith⟩
        exact mul_nonpos_of_nonpos_of_nonneg hu_neg.le (hω₀_range θ).1
    have h_int_S0 : ∫ θ in S 0, u θ ∂E.G = ∫ θ in stateSpace, (S 0).indicator u θ ∂E.G := by
      rw [setIntegral_indicator (hS_meas 0), inter_eq_self_of_subset_right (fun _ h => h.1)]
    rw [h_int_S0]
    refine setIntegral_mono_on ?_ (hu_int.indicator (hS_meas 0)) measurableSet_Icc h_pw
    obtain ⟨C, hC⟩ := hu_bdd
    refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
    rw [abs_mul]
    have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
    have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
    calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  · push Not at hf0
    let P : Set ℝ := {θ ∈ stateSpace | 0 < v θ}
    have hP_meas : MeasurableSet P := measurableSet_Icc.inter (measurableSet_lt measurable_const hv_meas)
    by_cases hGP : E.G P = 0
    · let A : Set ℝ := {θ ∈ stateSpace | v θ = 0 ∧ 0 ≤ u θ}
      have hA_meas : MeasurableSet A :=
        measurableSet_Icc.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
          (measurableSet_le measurable_const hu_meas))
      have hAv : 0 ≤ ∫ θ in A, v θ ∂E.G := by
        have : ∫ θ in A, v θ ∂E.G = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ hθ => hθ.2.1
        linarith
      have hA_sub : A ⊆ stateSpace := fun _ h => h.1
      refine ⟨A, hA_meas, hA_sub, hAv, ?_⟩
      have hvω_int : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hv_bdd
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |v θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |v θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hv_ae : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ ≤ 0 := by
        rw [ae_restrict_iff' measurableSet_stateSpace]
        have h_set : {θ | ¬ (θ ∈ stateSpace → v θ ≤ 0)} = P := by
          ext θ; simp [P, Classical.not_imp, not_le]
        rw [ae_iff, h_set]
        exact hGP
      have hvω_nonpos : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ * ω₀ θ ≤ 0 := by
        filter_upwards [hv_ae] with θ hθ
        exact mul_nonpos_of_nonpos_of_nonneg hθ (hω₀_range θ).1
      have hvω_le0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G ≤ 0 :=
        integral_nonpos_of_ae hvω_nonpos
      have hvω_eq0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G = 0 := le_antisymm hvω_le0 hω₀_v
      have hvω_ae0 : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ * ω₀ θ = 0 := by
        have h_nn : ∀ᵐ θ ∂(E.G.restrict stateSpace), 0 ≤ -(v θ * ω₀ θ) := by
          filter_upwards [hvω_nonpos] with θ hθ; linarith
        have h_int_nn : ∫ θ in stateSpace, -(v θ * ω₀ θ) ∂E.G = 0 := by
          rw [integral_neg, hvω_eq0, neg_zero]
        have h_ae := (integral_eq_zero_iff_of_nonneg_ae h_nn hvω_int.neg).mp h_int_nn
        filter_upwards [h_ae] with θ hθ
        exact neg_eq_zero.mp hθ
      have h_ae_le : ∀ᵐ θ ∂(E.G.restrict stateSpace), u θ * ω₀ θ ≤ A.indicator u θ := by
        filter_upwards [ae_restrict_mem measurableSet_stateSpace, hvω_ae0] with θ hθ hθ0
        rcases mul_eq_zero.mp hθ0 with hv0 | hω0
        · by_cases hu0 : 0 ≤ u θ
          · have hθA : θ ∈ A := ⟨hθ, hv0, hu0⟩
            rw [indicator_of_mem hθA]
            exact mul_le_of_le_one_right hu0 (hω₀_range θ).2
          · push Not at hu0
            have hθA : θ ∉ A := fun h => hu0.not_ge h.2.2
            rw [indicator_of_notMem hθA]
            exact mul_nonpos_of_nonpos_of_nonneg hu0.le (hω₀_range θ).1
        · rw [hω0, mul_zero]
          by_cases hθA : θ ∈ A
          · rw [indicator_of_mem hθA]; exact hθA.2.2
          · rw [indicator_of_notMem hθA]
      have h_int_A : ∫ θ in A, u θ ∂E.G = ∫ θ in stateSpace, A.indicator u θ ∂E.G := by
        rw [setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
      rw [h_int_A]
      refine integral_mono_ae ?_ (hu_int.indicator hA_meas) h_ae_le
      obtain ⟨C, hC⟩ := hu_bdd
      refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul]
      have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
      have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
      calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    · have hP_sub : P ⊆ stateSpace := fun _ h => h.1
      have hPv_pos : 0 < ∫ θ in P, v θ ∂E.G := by
        have h_nonneg : ∀ᵐ θ ∂(E.G.restrict P), 0 ≤ v θ := by
          filter_upwards [ae_restrict_mem hP_meas] with θ hθ; exact hθ.2.le
        have h_intP : IntegrableOn v P E.G := hv_int.mono_set hP_sub
        have h_nn : 0 ≤ ∫ θ in P, v θ ∂E.G := setIntegral_nonneg hP_meas fun _ hθ => hθ.2.le
        rcases eq_or_lt_of_le h_nn with h0 | hpos
        · exfalso
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_intP).mp h0.symm
          have hne0 : MeasurableSet {θ | v θ ≠ 0} := (measurableSet_eq_fun hv_meas measurable_const).compl
          have : E.G.restrict P {θ | v θ ≠ 0} = 0 := ae_iff.mp hae0
          rw [Measure.restrict_apply hne0] at this
          have h_sub : P ⊆ {θ | v θ ≠ 0} ∩ P := fun _ hθ => ⟨ne_of_gt hθ.2, hθ⟩
          exact hGP (measure_mono_null h_sub this)
        · exact hpos
      have hf_mono : Monotone f := by
        intro η₁ η₂ hη
        have h_pw : ∀ θ ∈ stateSpace, (S η₁).indicator v θ ≤ (S η₂).indicator v θ := by
          intro θ hθ
          by_cases h1 : θ ∈ S η₁ <;> by_cases h2 : θ ∈ S η₂
          · simp [h1, h2]
          · rw [indicator_of_mem h1, indicator_of_notMem h2]
            have h_1 : 0 ≤ u θ + η₁ * v θ := h1.2
            have h_2 : u θ + η₂ * v θ < 0 := by
              by_contra h; push Not at h; exact h2 ⟨hθ, h⟩
            have : (η₂ - η₁) * v θ < 0 := by linarith
            have h_lt : η₁ < η₂ := lt_of_le_of_ne hη (fun heq => by subst heq; exact h2 h1)
            nlinarith
          · rw [indicator_of_notMem h1, indicator_of_mem h2]
            have h_1 : u θ + η₁ * v θ < 0 := by
              by_contra h; push Not at h; exact h1 ⟨hθ, h⟩
            have h_2 : 0 ≤ u θ + η₂ * v θ := h2.2
            have : 0 < (η₂ - η₁) * v θ := by linarith
            have h_lt : η₁ < η₂ := lt_of_le_of_ne hη (fun heq => by subst heq; exact h1 h2)
            nlinarith
          · simp [h1, h2]
        have h_eq1 : f η₁ = ∫ θ in stateSpace, (S η₁).indicator v θ ∂E.G := by
          rw [setIntegral_indicator (hS_meas η₁), inter_eq_self_of_subset_right (fun _ h => h.1)]
        have h_eq2 : f η₂ = ∫ θ in stateSpace, (S η₂).indicator v θ ∂E.G := by
          rw [setIntegral_indicator (hS_meas η₂), inter_eq_self_of_subset_right (fun _ h => h.1)]
        rw [h_eq1, h_eq2]
        exact setIntegral_mono_on (hv_int.indicator (hS_meas η₁)) (hv_int.indicator (hS_meas η₂))
          measurableSet_Icc h_pw
      have h_lim_inf : Filter.Tendsto (fun n : ℕ => f (n : ℝ)) Filter.atTop (𝓝 (∫ θ in P, v θ ∂E.G)) := by
        have h_eq_fn : (fun n : ℕ => f (n : ℝ)) = fun n : ℕ => ∫ θ in stateSpace, (S (n : ℝ)).indicator v θ ∂E.G := by
          ext n
          rw [setIntegral_indicator (hS_meas (n : ℝ)), inter_eq_self_of_subset_right (fun _ h => h.1)]
        have h_eq_P : ∫ θ in P, v θ ∂E.G = ∫ θ in stateSpace, P.indicator v θ ∂E.G := by
          rw [setIntegral_indicator hP_meas, inter_eq_self_of_subset_right hP_sub]
        rw [h_eq_fn, h_eq_P]
        refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
          (fun n => (hv_meas.indicator (hS_meas (n : ℝ))).aestronglyMeasurable)
          hv_int.abs (fun n => ?_) ?_
        · filter_upwards with θ
          rw [Real.norm_eq_abs]
          by_cases hθ : θ ∈ S (n : ℝ) <;> simp [hθ, abs_nonneg]
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
          rcases lt_trichotomy (v θ) 0 with hv_neg | hv_zero | hv_pos
          · have hθP : θ ∉ P := fun h => hv_neg.not_gt h.2
            rw [indicator_of_notMem hθP]
            obtain ⟨C, hC⟩ := hu_bdd
            have hCθ : u θ ≤ C := le_trans (le_abs_self _) (hC θ hθ)
            obtain ⟨N, hN⟩ := exists_nat_gt (C / (-v θ))
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hn_gt : C / (-v θ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            have h_neg : u θ + (n : ℝ) * v θ < 0 := by
              have : C < (n : ℝ) * (-v θ) := (div_lt_iff₀ (neg_pos.mpr hv_neg)).mp hn_gt
              linarith
            rw [indicator_of_notMem]; exact fun (h : θ ∈ S (n : ℝ)) => h_neg.not_ge h.2
          · simp only [hv_zero, Set.indicator_apply, ite_self, tendsto_const_nhds]
          · have hθP : θ ∈ P := ⟨hθ, hv_pos⟩
            rw [indicator_of_mem hθP]
            obtain ⟨C, hC⟩ := hu_bdd
            have hCθ : -C ≤ u θ := by linarith [neg_abs_le (u θ), hC θ hθ]
            obtain ⟨N, hN⟩ := exists_nat_gt (C / v θ)
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hn_gt : C / v θ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            have h_pos : 0 ≤ u θ + (n : ℝ) * v θ := by
              have : C < (n : ℝ) * v θ := (div_lt_iff₀ hv_pos).mp hn_gt
              linarith
            rw [indicator_of_mem]; exact ⟨hθ, h_pos⟩
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_lim_inf) _ (half_pos hPv_pos)
      have hN_nonneg : 0 ≤ f (N : ℝ) := by
        have := abs_sub_lt_iff.mp (hN N le_rfl)
        linarith
      let T : Set ℝ := {η : ℝ | 0 ≤ η ∧ 0 ≤ f η}
      have hT_ne : T.Nonempty := ⟨(N : ℝ), Nat.cast_nonneg N, hN_nonneg⟩
      have hT_bdd : BddBelow T := ⟨0, fun _ h => h.1⟩
      let ηs : ℝ := sInf T
      have hηs_nn : 0 ≤ ηs := le_csInf hT_ne fun _ h => h.1
      let E0 : Set ℝ := {θ ∈ stateSpace | u θ + ηs * v θ = 0}
      let B : Set ℝ := E0 ∩ {θ | 0 ≤ v θ}
      let Cset : Set ℝ := E0 ∩ {θ | v θ < 0}
      let A_plus : Set ℝ := S_strict ηs ∪ B
      have hE0_meas : MeasurableSet E0 :=
        measurableSet_Icc.inter (measurableSet_eq_fun (hu_meas.add (measurable_const.mul hv_meas)) measurable_const)
      have hB_meas : MeasurableSet B := hE0_meas.inter (measurableSet_le measurable_const hv_meas)
      have hC_meas : MeasurableSet Cset := hE0_meas.inter (measurableSet_lt hv_meas measurable_const)
      have hAp_meas : MeasurableSet A_plus := (hSs_meas ηs).union hB_meas
      have hAp_sub : A_plus ⊆ stateSpace := union_subset (fun _ h => h.1) (fun _ h => h.1.1)
      have hAp_v : 0 ≤ ∫ θ in A_plus, v θ ∂E.G := by
        have h_lim_plus : Filter.Tendsto (fun n : ℕ => f (ηs + 1 / (n + 1 : ℝ))) Filter.atTop
            (𝓝 (∫ θ in A_plus, v θ ∂E.G)) := by
          have h_eq_fn : (fun n : ℕ => f (ηs + 1 / (n + 1 : ℝ))) =
              fun n : ℕ => ∫ θ in stateSpace, (S (ηs + 1 / (n + 1 : ℝ))).indicator v θ ∂E.G := by
            ext n
            rw [setIntegral_indicator (hS_meas _), inter_eq_self_of_subset_right (fun _ h => h.1)]
          have h_eq_Ap : ∫ θ in A_plus, v θ ∂E.G = ∫ θ in stateSpace, A_plus.indicator v θ ∂E.G := by
            rw [setIntegral_indicator hAp_meas, inter_eq_self_of_subset_right hAp_sub]
          rw [h_eq_fn, h_eq_Ap]
          refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
            (fun n => (hv_meas.indicator (hS_meas (ηs + 1 / (n + 1 : ℝ)))).aestronglyMeasurable)
            hv_int.abs (fun n => ?_) ?_
          · filter_upwards with θ
            rw [Real.norm_eq_abs]
            by_cases hθ : θ ∈ S (ηs + 1 / (n + 1 : ℝ))
            · rw [indicator_of_mem hθ]
            · rw [indicator_of_notMem hθ, abs_zero]; exact abs_nonneg _
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
            rcases lt_trichotomy (u θ + ηs * v θ) 0 with hlt | heq | hgt
            · have hθAp : θ ∉ A_plus := by
                rintro (h1 | h2)
                · exact hlt.not_gt h1.2
                · exact hlt.ne h2.1.2
              rw [indicator_of_notMem hθAp]
              rcases le_or_gt (v θ) 0 with hv_le | hv_pos
              · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have h1 : 1 / (n + 1 : ℝ) * v θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv_le
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
              · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hlt) hv_pos)
                refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
                have h_div : 1 / (n + 1 : ℝ) < -(u θ + ηs * v θ) / v θ := by
                  have : 1 / (n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by gcongr
                  exact lt_of_le_of_lt this hM
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have : 1 / (n + 1 : ℝ) * v θ < -(u θ + ηs * v θ) := (lt_div_iff₀ hv_pos).mp h_div
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
            · by_cases hv_nn : 0 ≤ v θ
              · have hθAp : θ ∈ A_plus := Or.inr ⟨⟨hθ, heq⟩, hv_nn⟩
                rw [indicator_of_mem hθAp]
                refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 0 ≤ 1 / (n + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
              · push Not at hv_nn
                have hθAp : θ ∉ A_plus := by
                  rintro (h1 | h2)
                  · exact h1.2.ne' heq
                  · exact hv_nn.not_ge h2.2
                rw [indicator_of_notMem hθAp]
                refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have : 1 / (n + 1 : ℝ) * v θ < 0 := mul_neg_of_pos_of_neg (by positivity) hv_nn
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
            · have hθAp : θ ∈ A_plus := Or.inl ⟨hθ, hgt⟩
              rw [indicator_of_mem hθAp]
              rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
              · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 0 ≤ 1 / (n + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
              · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hgt (neg_pos.mpr hv_neg))
                refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
                have h_div : 1 / (n + 1 : ℝ) < (u θ + ηs * v θ) / (-v θ) := by
                  have : 1 / (n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by gcongr
                  exact lt_of_le_of_lt this hM
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 1 / (n + 1 : ℝ) * (-v θ) < u θ + ηs * v θ := (lt_div_iff₀ (neg_pos.mpr hv_neg)).mp h_div
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
        have h_ev : ∀ n : ℕ, 0 ≤ f (ηs + 1 / (n + 1 : ℝ)) := by
          intro n
          have h_lt : ηs < ηs + 1 / (n + 1 : ℝ) := by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
          obtain ⟨η, hηT, hη_lt⟩ := exists_lt_of_csInf_lt hT_ne h_lt
          exact hηT.2.trans (hf_mono hη_lt.le)
        exact ge_of_tendsto h_lim_plus (Filter.Eventually.of_forall h_ev)
      have h_exists_A : ∃ A : Set ℝ, MeasurableSet A ∧ S_strict ηs ⊆ A ∧ A ⊆ S_strict ηs ∪ E0 ∧
          ∫ θ in A, v θ ∂E.G = 0 := by
        rcases eq_or_lt_of_le hηs_nn with hηs_0 | hηs_pos
        · have h_union : A_plus ∪ Cset = S 0 := by
            ext θ
            simp only [A_plus, S_strict, B, Cset, E0, S, ← hηs_0, zero_mul, add_zero, mem_union,
              mem_inter_iff, mem_setOf_eq]
            constructor
            · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩)
              · exact ⟨h1, h2.le⟩
              · exact ⟨h1, h2.ge⟩
              · exact ⟨h1, h2.ge⟩
            · rintro ⟨h1, h2⟩
              rcases lt_or_eq_of_le h2 with hgt | heq
              · exact Or.inl (Or.inl ⟨h1, hgt⟩)
              · rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
                · exact Or.inl (Or.inr ⟨⟨h1, heq.symm⟩, hv_nn⟩)
                · exact Or.inr ⟨⟨h1, heq.symm⟩, hv_neg⟩
          have h_disj : Disjoint A_plus Cset := by
            rw [disjoint_left]
            rintro θ (h1 | h2) h3
            · exact h1.2.ne' h3.1.2
            · linarith [show (0 : ℝ) ≤ v θ from h2.2, show v θ < 0 from h3.2]
          have h_neg : ∫ θ in A_plus ∪ Cset, v θ ∂E.G ≤ 0 := by
            rw [h_union]; exact hf0.le
          obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
            hAp_meas hC_meas hAp_sub (fun _ h => h.1.1) h_disj (Or.inr ⟨h_neg, hAp_v⟩)
          refine ⟨A, hA_meas, subset_union_left.trans hA1, hA2.trans ?_, hAv⟩
          rintro θ ((h1 | h2) | h3)
          · exact Or.inl h1
          · exact Or.inr h2.1
          · exact Or.inr h3.1
        · let A_minus : Set ℝ := S_strict ηs ∪ Cset
          have hAm_meas : MeasurableSet A_minus := (hSs_meas ηs).union hC_meas
          have hAm_sub : A_minus ⊆ stateSpace := union_subset (fun _ h => h.1) (fun _ h => h.1.1)
          have hAm_v : ∫ θ in A_minus, v θ ∂E.G ≤ 0 := by
            obtain ⟨M, hM⟩ := exists_nat_one_div_lt hηs_pos
            have h_lim_minus : Filter.Tendsto (fun n : ℕ => f (ηs - 1 / (n + M + 1 : ℝ))) Filter.atTop
                (𝓝 (∫ θ in A_minus, v θ ∂E.G)) := by
              have h_eq_fn : (fun n : ℕ => f (ηs - 1 / (n + M + 1 : ℝ))) =
                  fun n : ℕ => ∫ θ in stateSpace, (S (ηs - 1 / (n + M + 1 : ℝ))).indicator v θ ∂E.G := by
                ext n
                rw [setIntegral_indicator (hS_meas _), inter_eq_self_of_subset_right (fun _ h => h.1)]
              have h_eq_Am : ∫ θ in A_minus, v θ ∂E.G = ∫ θ in stateSpace, A_minus.indicator v θ ∂E.G := by
                rw [setIntegral_indicator hAm_meas, inter_eq_self_of_subset_right hAm_sub]
              rw [h_eq_fn, h_eq_Am]
              refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
                (fun n => (hv_meas.indicator (hS_meas (ηs - 1 / (n + M + 1 : ℝ)))).aestronglyMeasurable)
                hv_int.abs (fun n => ?_) ?_
              · filter_upwards with θ
                rw [Real.norm_eq_abs]
                by_cases hθ : θ ∈ S (ηs - 1 / (n + M + 1 : ℝ))
                · rw [indicator_of_mem hθ]
                · rw [indicator_of_notMem hθ, abs_zero]; exact abs_nonneg _
              · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                rcases lt_trichotomy (u θ + ηs * v θ) 0 with hlt | heq | hgt
                · have hθAm : θ ∉ A_minus := by
                    rintro (h1 | h2)
                    · exact hlt.not_gt h1.2
                    · exact hlt.ne h2.1.2
                  rw [indicator_of_notMem hθAm]
                  rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
                  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                      have : 0 ≤ 1 / (n + M + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                      linarith
                    rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hlt) (neg_pos.mpr hv_neg))
                    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn => ?_
                    have h_div : 1 / (n + M + 1 : ℝ) < -(u θ + ηs * v θ) / (-v θ) := by
                      have : 1 / (n + M + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
                        gcongr; norm_cast; omega
                      exact lt_of_le_of_lt this hK
                    have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                      have : 1 / (n + M + 1 : ℝ) * (-v θ) < -(u θ + ηs * v θ) := (lt_div_iff₀ (neg_pos.mpr hv_neg)).mp h_div
                      linarith
                    rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                · rcases lt_or_ge (v θ) 0 with hv_neg | hv_nn
                  · have hθAm : θ ∈ A_minus := Or.inr ⟨⟨hθ, heq⟩, hv_neg⟩
                    rw [indicator_of_mem hθAm]
                    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ < 0 := mul_neg_of_pos_of_neg (by positivity) hv_neg
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
                  · rcases eq_or_lt_of_le hv_nn with hv_zero | hv_pos
                    · simp only [hv_zero, Set.indicator_apply, ite_self, tendsto_const_nhds]
                    · have hθAm : θ ∉ A_minus := by
                        rintro (h1 | h2)
                        · exact h1.2.ne' heq
                        · exact hv_pos.not_gt h2.2
                      rw [indicator_of_notMem hθAm]
                      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                      have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                        have : 0 < 1 / (n + M + 1 : ℝ) * v θ := mul_pos (by positivity) hv_pos
                        linarith
                      rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                · have hθAm : θ ∈ A_minus := Or.inl ⟨hθ, hgt⟩
                  rw [indicator_of_mem hθAm]
                  rcases le_or_gt (v θ) 0 with hv_le | hv_pos
                  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv_le
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
                  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hgt hv_pos)
                    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn => ?_
                    have h_div : 1 / (n + M + 1 : ℝ) < (u θ + ηs * v θ) / v θ := by
                      have : 1 / (n + M + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
                        gcongr; norm_cast; omega
                      exact lt_of_le_of_lt this hK
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ < u θ + ηs * v θ := (lt_div_iff₀ hv_pos).mp h_div
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
            have h_ev : ∀ n : ℕ, f (ηs - 1 / (n + M + 1 : ℝ)) ≤ 0 := by
              intro n
              have h_le : 1 / (n + M + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by
                gcongr; norm_cast; omega
              have h_nn : 0 ≤ ηs - 1 / (n + M + 1 : ℝ) := by linarith
              have h_lt : ηs - 1 / (n + M + 1 : ℝ) < ηs := by linarith [show (0 : ℝ) < 1 / (n + M + 1 : ℝ) by positivity]
              by_contra h_pos
              push Not at h_pos
              have h_mem : ηs - 1 / (n + M + 1 : ℝ) ∈ T := ⟨h_nn, h_pos.le⟩
              exact h_lt.not_ge (csInf_le hT_bdd h_mem)
            exact le_of_tendsto h_lim_minus (Filter.Eventually.of_forall h_ev)
          by_cases hSs_v : 0 ≤ ∫ θ in S_strict ηs, v θ ∂E.G
          · have h_disj : Disjoint (S_strict ηs) Cset := by
              rw [disjoint_left]
              intro θ h1 h2
              exact h1.2.ne' h2.1.2
            obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
              (hSs_meas ηs) hC_meas (fun _ h => h.1) (fun _ h => h.1.1) h_disj
              (Or.inr ⟨hAm_v, hSs_v⟩)
            exact ⟨A, hA_meas, hA1, hA2.trans (union_subset_union_right _ inter_subset_left), hAv⟩
          · push Not at hSs_v
            have h_disj : Disjoint (S_strict ηs) B := by
              rw [disjoint_left]
              intro θ h1 h2
              exact h1.2.ne' h2.1.2
            obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
              (hSs_meas ηs) hB_meas (fun _ h => h.1) (fun _ h => h.1.1) h_disj
              (Or.inl ⟨hSs_v.le, hAp_v⟩)
            exact ⟨A, hA_meas, hA1, hA2.trans (union_subset_union_right _ inter_subset_left), hAv⟩
      obtain ⟨A, hA_meas, hA_lo, hA_hi, hAv⟩ := h_exists_A
      have hA_sub : A ⊆ stateSpace := hA_hi.trans (union_subset (fun _ h => h.1) (fun _ h => h.1))
      refine ⟨A, hA_meas, hA_sub, hAv.ge, ?_⟩
      let w : ℝ → ℝ := fun θ => u θ + ηs * v θ
      have hw_int : IntegrableOn w stateSpace E.G := hu_int.add (hv_int.const_mul ηs)
      have hw_pw : ∀ θ ∈ stateSpace, w θ * ω₀ θ ≤ A.indicator w θ := by
        intro θ hθ
        rcases lt_trichotomy (w θ) 0 with hlt | heq | hgt
        · have hθA : θ ∉ A := by
            intro h
            rcases hA_hi h with h1 | h2
            · exact hlt.not_gt h1.2
            · exact hlt.ne h2.2
          rw [indicator_of_notMem hθA]
          exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hω₀_range θ).1
        · rw [heq, zero_mul]
          by_cases hθA : θ ∈ A <;> simp [hθA, heq]
        · have hθA : θ ∈ A := hA_lo ⟨hθ, hgt⟩
          rw [indicator_of_mem hθA]
          exact mul_le_of_le_one_right hgt.le (hω₀_range θ).2
      have hω₀_int_u : IntegrableOn (fun θ => u θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hu_bdd
        refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hω₀_int_v : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hv_bdd
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |v θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |v θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hwω₀_int : IntegrableOn (fun θ => w θ * ω₀ θ) stateSpace E.G := by
        have : (fun θ => w θ * ω₀ θ) = fun θ => u θ * ω₀ θ + ηs * (v θ * ω₀ θ) := by ext θ; simp [w]; ring
        rw [this]
        exact hω₀_int_u.add (hω₀_int_v.const_mul ηs)
      have h_int_ineq := setIntegral_mono_on hwω₀_int (hw_int.indicator hA_meas) measurableSet_Icc hw_pw
      have h_lhs : ∫ θ in stateSpace, w θ * ω₀ θ ∂E.G =
          ∫ θ in stateSpace, u θ * ω₀ θ ∂E.G + ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := by
        have : (fun θ => w θ * ω₀ θ) = fun θ => u θ * ω₀ θ + ηs * (v θ * ω₀ θ) := by ext θ; simp [w]; ring
        rw [this, integral_add hω₀_int_u (hω₀_int_v.const_mul ηs), integral_const_mul]
      have h_rhs : ∫ θ in stateSpace, A.indicator w θ ∂E.G =
          ∫ θ in A, u θ ∂E.G + ηs * ∫ θ in A, v θ ∂E.G := by
        rw [setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
        have : (fun θ => w θ) = fun θ => u θ + ηs * v θ := rfl
        rw [this, integral_add (hu_int.mono_set hA_sub) ((hv_int.mono_set hA_sub).const_mul ηs),
          integral_const_mul]
      rw [h_lhs, h_rhs, hAv, mul_zero, add_zero] at h_int_ineq
      have h_extra : 0 ≤ ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := mul_nonneg hηs_nn hω₀_v
      linarith

private lemma pStar_dominates_proposalRule (E : Env) (hE : E.Standing)
    {ω : ℝ → ℝ} (hω : IsProposalRule ω)
    (hω_ic : ∫ θ in stateSpace, E.u θ * (1 - ω θ) ∂E.G ≤ 0)
    (hω_pos : 0 < (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) *
        E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G}) :
    ∃ A : Set ℝ, E.PStarFeasible A ∧
      (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) *
        E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G} ≤ E.J A := by
  have := hE.G_prob
  have := hE.F_prob
  let acc : Set ℝ := {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G}
  have hF_nn : 0 ≤ E.F.real acc := measureReal_nonneg
  have hu_pos : 0 < ∫ θ in stateSpace, E.u θ * ω θ ∂E.G := by
    by_contra h_le
    push Not at h_le
    exact hω_pos.not_ge (mul_nonpos_of_nonpos_of_nonneg h_le hF_nn)
  have hF_pos : 0 < E.F.real acc := by
    by_contra h_le
    have hF0 : E.F.real acc = 0 := le_antisymm (not_lt.mp h_le) hF_nn
    rw [hF0, mul_zero] at hω_pos
    exact hω_pos.false
  have hacc_ne : acc.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hF_pos
  have h_extract_v : ∃ v : ℝ → ℝ, Measurable v ∧ (∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C) ∧
      (0 ≤ ∫ θ in stateSpace, v θ * ω θ ∂E.G) ∧
      (∀ l ∈ acc, ∀ θ ∈ stateSpace, v θ ≤ E.v θ l) := by
    by_cases h_min : ∃ l₀ ∈ acc, ∀ l ∈ acc, l₀ ≤ l
    · obtain ⟨l₀, hl₀_acc, hl₀_min⟩ := h_min
      obtain ⟨C_v, hCv⟩ := hE.v_bdd
      refine ⟨fun θ => E.v θ l₀, hE.v_meas.comp (measurable_id.prodMk measurable_const),
        ⟨C_v, fun θ hθ => hCv θ hθ l₀ hl₀_acc.1⟩, hl₀_acc.2, fun l hl θ hθ => ?_⟩
      exact (hE.v_strictMono θ hθ).monotoneOn hl₀_acc.1 hl.1 (hl₀_min l hl)
    · push Not at h_min
      let T : Set ℝ := Real.arctan '' acc
      have hT_ne : T.Nonempty := hacc_ne.image _
      have hT_bdd : BddBelow T := ⟨-Real.pi / 2, by
        rintro _ ⟨x, _, rfl⟩
        linarith [Real.neg_pi_div_two_lt_arctan x]⟩
      let a : ℝ := sInf T
      have hy : ∀ n : ℕ, ∃ l ∈ acc, Real.arctan l < a + 1 / (n + 1 : ℝ) := by
        intro n
        have h_lt : a < a + 1 / (n + 1 : ℝ) := by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        obtain ⟨y, hyT, hy_lt⟩ := exists_lt_of_csInf_lt hT_ne h_lt
        obtain ⟨l, hl_acc, rfl⟩ := hyT
        exact ⟨l, hl_acc, hy_lt⟩
      choose y hy_acc hy_lt using hy
      let lseq : ℕ → ℝ := Nat.rec (y 0) (fun n prev => min prev (y (n + 1)))
      have hlseq_acc : ∀ n, lseq n ∈ acc := by
        intro n
        induction n with
        | zero => exact hy_acc 0
        | succ k ih =>
          dsimp only [lseq]
          rcases min_cases (Nat.rec (y 0) (fun n prev => min prev (y (n + 1))) k) (y (k + 1)) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact ih
          · rw [h]; exact hy_acc (k + 1)
      have hlseq_anti : Antitone lseq := by
        refine antitone_nat_of_succ_le fun n => ?_
        exact min_le_left _ _
      have hlseq_cofinal : ∀ l ∈ acc, ∃ n : ℕ, lseq n ≤ l := by
        intro l hl
        obtain ⟨l', hl'_acc, hl'_lt⟩ := h_min l hl
        have ha_le : a ≤ Real.arctan l' := csInf_le hT_bdd ⟨l', hl'_acc, rfl⟩
        have h_diff : 0 < Real.arctan l - a := by
          linarith [Real.arctan_strictMono hl'_lt]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_diff
        have hyn_lt : Real.arctan (y n) < Real.arctan l := (hy_lt n).trans (by linarith)
        have hyn_l : y n < l := Real.arctan_strictMono.lt_iff_lt.mp hyn_lt
        refine ⟨n, ?_⟩
        cases n with
        | zero => exact hyn_l.le
        | succ k => exact (min_le_right _ _).trans hyn_l.le
      obtain ⟨C_v, hCv⟩ := hE.v_bdd
      let vstar : ℝ → ℝ := stateSpace.indicator (fun θ => ⨅ n : ℕ, E.v θ (lseq n))
      have hv_anti : ∀ θ ∈ stateSpace, Antitone (fun n => E.v θ (lseq n)) := by
        intro θ hθ m n hmn
        exact (hE.v_strictMono θ hθ).monotoneOn (hlseq_acc n).1 (hlseq_acc m).1 (hlseq_anti hmn)
      have hv_bdd_below : ∀ θ ∈ stateSpace, BddBelow (range (fun n => E.v θ (lseq n))) := by
        intro θ hθ
        refine ⟨-C_v, ?_⟩
        rintro _ ⟨n, rfl⟩
        linarith [neg_abs_le (E.v θ (lseq n)), hCv θ hθ (lseq n) (hlseq_acc n).1]
      have hv_tend : ∀ θ : ℝ,
          Filter.Tendsto (fun n : ℕ => stateSpace.indicator (fun θ => E.v θ (lseq n)) θ)
            Filter.atTop (𝓝 (vstar θ)) := by
        intro θ
        by_cases hθ : θ ∈ stateSpace
        · simp only [vstar, indicator_of_mem hθ]
          exact tendsto_atTop_ciInf (hv_anti θ hθ) (hv_bdd_below θ hθ)
        · simp only [vstar, indicator_of_notMem hθ]
          exact tendsto_const_nhds
      have hv_meas : Measurable vstar := by
        refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hv_tend)
        exact (hE.v_meas.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_stateSpace
      have hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |vstar θ| ≤ C := by
        refine ⟨C_v, fun θ hθ => ?_⟩
        simp only [vstar, indicator_of_mem hθ]
        rw [abs_le]
        constructor
        · exact le_ciInf fun n => by
            linarith [neg_abs_le (E.v θ (lseq n)), hCv θ hθ (lseq n) (hlseq_acc n).1]
        · exact (ciInf_le (hv_bdd_below θ hθ) 0).trans
            ((le_abs_self _).trans (hCv θ hθ (lseq 0) (hlseq_acc 0).1))
      have hv_int_nonneg : 0 ≤ ∫ θ in stateSpace, vstar θ * ω θ ∂E.G := by
        have hv_dom : IntegrableOn (fun _ => max C_v 0) stateSpace E.G :=
          integrableOn_const (measure_lt_top E.G _).ne
        have hv_lim : Filter.Tendsto
            (fun n : ℕ => ∫ θ in stateSpace, E.v θ (lseq n) * ω θ ∂E.G)
            Filter.atTop (𝓝 (∫ θ in stateSpace, vstar θ * ω θ ∂E.G)) := by
          have h_eq_fn : (fun n : ℕ => ∫ θ in stateSpace, E.v θ (lseq n) * ω θ ∂E.G) =
              fun n : ℕ => ∫ θ in stateSpace,
                (stateSpace.indicator (fun θ => E.v θ (lseq n)) θ) * ω θ ∂E.G := by
            ext n
            refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
            simp [hθ]
          rw [h_eq_fn]
          refine tendsto_integral_of_dominated_convergence (fun _ => max C_v 0)
            (fun n => (((hE.v_meas.comp (measurable_id.prodMk measurable_const)).indicator
              measurableSet_stateSpace).mul hω.1).aestronglyMeasurable)
            hv_dom (fun n => ?_) ?_
          · filter_upwards [ae_restrict_mem measurableSet_stateSpace] with θ hθ
            rw [Real.norm_eq_abs, indicator_of_mem hθ, abs_mul, abs_of_nonneg (hω.2 θ).1]
            calc |E.v θ (lseq n)| * ω θ ≤ |E.v θ (lseq n)| * 1 :=
                  mul_le_mul_of_nonneg_left (hω.2 θ).2 (abs_nonneg _)
              _ = |E.v θ (lseq n)| := mul_one _
              _ ≤ C_v := hCv θ hθ (lseq n) (hlseq_acc n).1
              _ ≤ max C_v 0 := le_max_left _ _
          · filter_upwards with θ
            exact (hv_tend θ).mul tendsto_const_nhds
        exact ge_of_tendsto hv_lim (Filter.Eventually.of_forall fun n => (hlseq_acc n).2)
      refine ⟨vstar, hv_meas, hv_bdd, hv_int_nonneg, fun l hl θ hθ => ?_⟩
      obtain ⟨n, hn⟩ := hlseq_cofinal l hl
      simp only [vstar, indicator_of_mem hθ]
      exact (ciInf_le (hv_bdd_below θ hθ) n).trans
        ((hE.v_strictMono θ hθ).monotoneOn (hlseq_acc n).1 hl.1 hn)
  obtain ⟨v, hv_meas, hv_bdd, hv_int_nn, hv_le⟩ := h_extract_v
  obtain ⟨A, hA_meas, hA_sub, hAv, hAu⟩ := neyman_pearson_bang_bang E hE hv_meas hv_bdd hω hv_int_nn
  have hu_int : IntegrableOn E.u stateSpace E.G :=
    integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
  have huω_int : IntegrableOn (fun θ => E.u θ * ω θ) stateSpace E.G := by
    obtain ⟨C_u, hCu⟩ := hE.u_bdd
    refine integrableOn_stateSpace_of_bounded (hE.u_meas.mul hω.1) ⟨max C_u 0, fun θ hθ => ?_⟩
    rw [abs_mul, abs_of_nonneg (hω.2 θ).1]
    calc |E.u θ| * ω θ ≤ |E.u θ| * 1 := mul_le_mul_of_nonneg_left (hω.2 θ).2 (abs_nonneg _)
      _ = |E.u θ| := mul_one _
      _ ≤ C_u := hCu θ hθ
      _ ≤ max C_u 0 := le_max_left _ _
  have hA_ic : ∫ θ in stateSpace \ A, E.u θ ∂E.G ≤ 0 := by
    have h_split : ∫ θ in A, E.u θ ∂E.G + ∫ θ in stateSpace \ A, E.u θ ∂E.G =
        ∫ θ in stateSpace, E.u θ ∂E.G := by
      rw [← setIntegral_union (disjoint_sdiff_self_right) (measurableSet_stateSpace.diff hA_meas)
        (hu_int.mono_set hA_sub) (hu_int.mono_set diff_subset),
        union_diff_cancel hA_sub]
    have h_sub_ic : ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in stateSpace, E.u θ * ω θ ∂E.G ≤ 0 := by
      have h_eq : (fun θ => E.u θ * (1 - ω θ)) = fun θ => E.u θ - E.u θ * ω θ := by ext θ; ring
      rw [h_eq, integral_sub hu_int huω_int] at hω_ic
      exact hω_ic
    linarith
  have hA_feas : E.PStarFeasible A := ⟨hA_meas, hA_sub, fun _ => hA_ic⟩
  have h_acc_sub : acc ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in A, E.v θ l ∂E.G} := by
    intro l hl
    refine ⟨hl.1, hAv.trans ?_⟩
    obtain ⟨C_v, hCv⟩ := hv_bdd
    obtain ⟨C_v', hCv'⟩ := hE.v_bdd
    refine setIntegral_mono_on (integrableOn_stateSpace_of_bounded hv_meas ⟨C_v, hCv⟩ |>.mono_set hA_sub)
      (integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
        ⟨C_v', fun θ hθ => hCv' θ hθ l hl.1⟩ |>.mono_set hA_sub) hA_meas fun θ hθ => hv_le l hl θ (hA_sub hθ)
  have h_acc_le : E.F.real acc ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in A, E.v θ l ∂E.G} :=
    measureReal_mono h_acc_sub
  refine ⟨A, hA_feas, ?_⟩
  dsimp only [Env.J]
  exact mul_le_mul hAu h_acc_le hF_nn (hu_pos.le.trans hAu)

/-! ### Part (i): Existence of a `(P*)` optimizer -/

private lemma exists_PStar_sol (E : Env) (hE : E.Standing) :
    ∃ Θ₁, E.SolvesPStar Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  let S_PStar : Set ℝ := E.J '' {Θ₁ | E.PStarFeasible Θ₁}
  have h_empty_feas : E.PStarFeasible ∅ :=
    ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  have hS_ne : S_PStar.Nonempty := ⟨E.J ∅, ∅, h_empty_feas, rfl⟩
  obtain ⟨C_u, hCu⟩ := hE.u_bdd
  have h_bdd_J : ∀ Θ₁, E.PStarFeasible Θ₁ → |E.J Θ₁| ≤ max C_u 0 := by
    intro Θ₁ ⟨hΘ_meas, hΘ_sub, _⟩
    dsimp only [Env.J]
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have h_u_le : |∫ θ in Θ₁, E.u θ ∂E.G| ≤ max C_u 0 := by
      have hb : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ max C_u 0 * E.G.real Θ₁ := by
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top E.G _) fun θ hθ => ?_
        rw [Real.norm_eq_abs]
        exact (hCu θ (hΘ_sub hθ)).trans (le_max_left _ _)
      rw [Real.norm_eq_abs] at hb
      calc |∫ θ in Θ₁, E.u θ ∂E.G| ≤ max C_u 0 * E.G.real Θ₁ := hb
        _ ≤ max C_u 0 * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (le_max_right _ _)
        _ = max C_u 0 := mul_one _
    calc |∫ θ in Θ₁, E.u θ ∂E.G| * E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G}
        ≤ max C_u 0 * 1 := mul_le_mul h_u_le measureReal_le_one measureReal_nonneg (le_max_right _ _)
      _ = max C_u 0 := mul_one _
  have hS_bdd : BddAbove S_PStar := ⟨max C_u 0, by
    rintro _ ⟨Θ₁, hΘ₁, rfl⟩
    exact (le_abs_self _).trans (h_bdd_J Θ₁ hΘ₁)⟩
  let M : ℝ := sSup S_PStar
  have hM_nn : 0 ≤ M := by
    have hJ0 : E.J ∅ = 0 := by simp [Env.J]
    rw [← hJ0]
    exact le_csSup hS_bdd ⟨∅, h_empty_feas, rfl⟩
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · refine ⟨∅, h_empty_feas, fun Θ₁ hΘ₁ => ?_⟩
    have h1 : E.J Θ₁ ≤ M := le_csSup hS_bdd ⟨Θ₁, hΘ₁, rfl⟩
    have hJ0 : E.J ∅ = 0 := by simp [Env.J]
    linarith
  · have h_seq : ∀ n : ℕ, ∃ Θ₁ : Set ℝ, E.PStarFeasible Θ₁ ∧
        max (M / 2) (M - 1 / (n + 1 : ℝ)) < E.J Θ₁ := by
      intro n
      have h_lt : max (M / 2) (M - 1 / (n + 1 : ℝ)) < M := by
        refine max_lt (by linarith) (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_lt_csSup hS_ne h_lt
      obtain ⟨Θ₁, hΘ₁, rfl⟩ := hyS
      exact ⟨Θ₁, hΘ₁, hy_lt⟩
    choose Θseq hΘ_feas hΘ_lt using h_seq
    let ω : ℕ → ℝ → ℝ := fun n => (Θseq n).indicator (fun _ => (1 : ℝ))
    have hω_rule : ∀ n, IsProposalRule (ω n) := by
      intro n
      refine ⟨measurable_const.indicator (hΘ_feas n).1, fun θ => ?_⟩
      by_cases hθ : θ ∈ Θseq n <;> simp [ω, hθ]
    obtain ⟨σ, ωs, hσ, hωs, h_conv⟩ := weak_star_subseq E hE ω hω_rule
    have hu_meas : Measurable E.u := hE.u_meas
    have hu_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |E.u θ| ≤ C := hE.u_bdd
    have h_conv_u := h_conv E.u hu_meas hu_bdd
    have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hu_meas hu_bdd
    have hωs_int_u : IntegrableOn (fun θ => E.u θ * ωs θ) stateSpace E.G := by
      refine integrableOn_stateSpace_of_bounded (hu_meas.mul hωs.1) ⟨max C_u 0, fun θ hθ => ?_⟩
      rw [abs_mul, abs_of_nonneg (hωs.2 θ).1]
      calc |E.u θ| * ωs θ ≤ |E.u θ| * 1 := mul_le_mul_of_nonneg_left (hωs.2 θ).2 (abs_nonneg _)
        _ = |E.u θ| := mul_one _
        _ ≤ C_u := hCu θ hθ
        _ ≤ max C_u 0 := le_max_left _ _
    have h_int_sub_s : ∫ θ in stateSpace, E.u θ * (1 - ωs θ) ∂E.G =
        ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in stateSpace, E.u θ * ωs θ ∂E.G := by
      have h_eq : (fun θ => E.u θ * (1 - ωs θ)) = fun θ => E.u θ - E.u θ * ωs θ := by ext θ; ring
      rw [h_eq, integral_sub hu_int hωs_int_u]
    have hωs_ic : ∫ θ in stateSpace, E.u θ * (1 - ωs θ) ∂E.G ≤ 0 := by
      have h_step : ∀ n : ℕ, ∫ θ in stateSpace, E.u θ * (1 - ω (σ n) θ) ∂E.G ≤ 0 := by
        intro n
        have hΘ_ne : Θseq (σ n) ≠ ∅ := by
          intro h_em
          have hJ_em : E.J (Θseq (σ n)) = 0 := by simp [Env.J, h_em]
          have h_gt0 : 0 < E.J (Θseq (σ n)) :=
            lt_of_le_of_lt (le_trans (half_pos hM_pos).le (le_max_left _ _)) (hΘ_lt (σ n))
          linarith
        have h_eq : ∫ θ in stateSpace, E.u θ * (1 - ω (σ n) θ) ∂E.G =
            ∫ θ in stateSpace \ Θseq (σ n), E.u θ ∂E.G := by
          have h_ind_eq : ∫ θ in stateSpace, E.u θ * (1 - ω (σ n) θ) ∂E.G =
              ∫ θ in stateSpace, (stateSpace \ Θseq (σ n)).indicator E.u θ ∂E.G := by
            refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθs => ?_
            by_cases hθ : θ ∈ Θseq (σ n) <;> simp [ω, hθs, hθ]
          rw [h_ind_eq, setIntegral_indicator (measurableSet_stateSpace.diff (hΘ_feas (σ n)).1),
            inter_eq_self_of_subset_right diff_subset]
        rw [h_eq]
        exact (hΘ_feas (σ n)).2.2 hΘ_ne
      have h_lim_ic : Filter.Tendsto (fun n => ∫ θ in stateSpace, E.u θ * (1 - ω (σ n) θ) ∂E.G)
          Filter.atTop (𝓝 (∫ θ in stateSpace, E.u θ * (1 - ωs θ) ∂E.G)) := by
        have h_eq_n : (fun n => ∫ θ in stateSpace, E.u θ * (1 - ω (σ n) θ) ∂E.G) =
            fun n => ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G := by
          ext n
          have h_int_n : IntegrableOn (fun θ => E.u θ * ω (σ n) θ) stateSpace E.G := by
            refine integrableOn_stateSpace_of_bounded (hu_meas.mul (hω_rule (σ n)).1) ⟨max C_u 0, fun θ hθ => ?_⟩
            rw [abs_mul, abs_of_nonneg ((hω_rule (σ n)).2 θ).1]
            calc |E.u θ| * ω (σ n) θ ≤ |E.u θ| * 1 :=
                  mul_le_mul_of_nonneg_left ((hω_rule (σ n)).2 θ).2 (abs_nonneg _)
              _ = |E.u θ| := mul_one _
              _ ≤ C_u := hCu θ hθ
              _ ≤ max C_u 0 := le_max_left _ _
          have h_eq : (fun θ => E.u θ * (1 - ω (σ n) θ)) = fun θ => E.u θ - E.u θ * ω (σ n) θ := by
            ext θ; ring
          rw [h_eq, integral_sub hu_int h_int_n]
        rw [h_eq_n, h_int_sub_s]
        exact tendsto_const_nhds.sub h_conv_u
      exact le_of_tendsto h_lim_ic (Filter.Eventually.of_forall h_step)
    let acc_n : ℕ → Set ℝ := fun n => {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω (σ n) θ ∂E.G}
    let accs : Set ℝ := {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ωs θ ∂E.G}
    have h_v_ind_eq : ∀ n l, ∫ θ in Θseq (σ n), E.v θ l ∂E.G =
        ∫ θ in stateSpace, E.v θ l * ω (σ n) θ ∂E.G := by
      intro n l
      have h_eq : (fun θ => E.v θ l * ω (σ n) θ) = (Θseq (σ n)).indicator (fun θ => E.v θ l) := by
        ext θ; by_cases hθ : θ ∈ Θseq (σ n) <;> simp [ω, hθ]
      rw [h_eq, setIntegral_indicator (hΘ_feas (σ n)).1, inter_eq_self_of_subset_right (hΘ_feas (σ n)).2.1]
    have h_u_σ_eq : ∀ n, ∫ θ in Θseq (σ n), E.u θ ∂E.G =
        ∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G := fun n => by
      have h_eq : (fun θ => E.u θ * ω (σ n) θ) = (Θseq (σ n)).indicator E.u := by
        ext θ; by_cases hθ : θ ∈ Θseq (σ n) <;> simp [ω, hθ]
      rw [h_eq, setIntegral_indicator (hΘ_feas (σ n)).1, inter_eq_self_of_subset_right (hΘ_feas (σ n)).2.1]
    have h_J_eq : ∀ n, E.J (Θseq (σ n)) =
        (∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G) * E.F.real (acc_n n) := by
      intro n
      dsimp only [Env.J, acc_n]
      rw [h_u_σ_eq n]
      congr 2
      ext l
      simp [h_v_ind_eq n l]
    have h_acc_n_meas : ∀ n, MeasurableSet (acc_n n) := by
      intro n
      have hv_prod : Measurable (fun p : ℝ × ℝ => E.v p.2 p.1 * ω (σ n) p.2) :=
        (hE.v_meas.comp (measurable_snd.prodMk measurable_fst)).mul ((hω_rule (σ n)).1.comp measurable_snd)
      have h_sm : StronglyMeasurable (fun l => ∫ θ in stateSpace, E.v θ l * ω (σ n) θ ∂E.G) :=
        hv_prod.stronglyMeasurable.integral_prod_right
      exact hE.Λ_meas.inter (measurableSet_le measurable_const h_sm.measurable)
    let U : ℕ → Set ℝ := fun N => ⋃ n : ℕ, ⋃ (_ : N ≤ n), acc_n n
    have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => h_acc_n_meas n
    have hU_anti : Antitone U := by
      intro N₁ N₂ hN
      exact iUnion₂_mono' fun n hn => ⟨n, hN.trans hn, subset_rfl⟩
    have h_inter_sub : (⋂ N : ℕ, U N) ⊆ accs := by
      intro l hl
      rw [mem_iInter] at hl
      have h_sub : ∀ k : ℕ, ∃ n ≥ k, l ∈ acc_n n := fun k => by
        obtain ⟨n, hn, hln⟩ := mem_iUnion₂.mp (hl k)
        exact ⟨n, hn, hln⟩
      have hlΛ : l ∈ E.Λ := (h_sub 0).choose_spec.2.1
      refine ⟨hlΛ, ?_⟩
      obtain ⟨C_v, hCv⟩ := hE.v_bdd
      have h_conv_v := h_conv (fun θ => E.v θ l)
        (hE.v_meas.comp (measurable_id.prodMk measurable_const)) ⟨C_v, fun θ hθ => hCv θ hθ l hlΛ⟩
      by_contra h_neg
      push Not at h_neg
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h_conv_v (-(∫ θ in stateSpace, E.v θ l * ωs θ ∂E.G)) (neg_pos.mpr h_neg)
      obtain ⟨n, hnK, hln⟩ := h_sub K
      have h_lt := hK n hnK
      rw [Real.dist_eq] at h_lt
      have h_ev := hln.2
      have h_abs := abs_lt.mp h_lt
      linarith
    have h_u_pos : ∀ n, 0 < ∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G := by
      intro n
      have h_gt0 : 0 < E.J (Θseq (σ n)) :=
        lt_of_le_of_lt (le_trans (half_pos hM_pos).le (le_max_left _ _)) (hΘ_lt (σ n))
      rw [h_J_eq n] at h_gt0
      by_contra h_le
      push Not at h_le
      exact h_gt0.not_ge (mul_nonpos_of_nonpos_of_nonneg h_le measureReal_nonneg)
    have h_bound_U : ∀ N : ℕ, M ≤ (∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real (U N) := by
      intro N
      have h_step_U : ∀ n ≥ N, E.J (Θseq (σ n)) ≤
          (∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G) * E.F.real (U N) := by
        intro n hn
        rw [h_J_eq n]
        refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top E.F _)) (h_u_pos n).le
        exact subset_iUnion₂ (s := fun n _ => acc_n n) n hn
      have h_lim_J : Filter.Tendsto (fun n => M - 1 / ((σ n : ℝ) + 1)) Filter.atTop (𝓝 M) := by
        have h_inv : Filter.Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
        simpa using (tendsto_const_nhds (x := M)).sub h_inv
      have h_lim_rhs : Filter.Tendsto
          (fun n => (∫ θ in stateSpace, E.u θ * ω (σ n) θ ∂E.G) * E.F.real (U N))
          Filter.atTop (𝓝 ((∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real (U N))) :=
        h_conv_u.mul tendsto_const_nhds
      refine le_of_tendsto_of_tendsto h_lim_J h_lim_rhs ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have h1 : M - 1 / ((σ n : ℝ) + 1) ≤ E.J (Θseq (σ n)) := by
        have h_s_ge : n ≤ σ n := hσ.id_le n
        have h_div : 1 / ((σ n : ℝ) + 1) ≤ 1 / ((σ n : ℝ) + 1) := le_rfl
        exact le_trans (le_max_right _ _) (hΘ_lt (σ n)).le
      exact h1.trans (h_step_U n hn)
    have h_lim_U : Filter.Tendsto (fun N : ℕ => E.F.real (U N)) Filter.atTop
        (𝓝 (E.F.real (⋂ N : ℕ, U N))) := by
      refine (ENNReal.tendsto_toReal (measure_ne_top E.F _)).comp ?_
      exact tendsto_measure_iInter_atTop (fun N => (hU_meas N).nullMeasurableSet) hU_anti
        ⟨0, measure_ne_top E.F _⟩
    have hu_ωs_nn : 0 ≤ ∫ θ in stateSpace, E.u θ * ωs θ ∂E.G :=
      ge_of_tendsto h_conv_u (Filter.Eventually.of_forall fun n => (h_u_pos n).le)
    have h_bound_inter : M ≤ (∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real (⋂ N : ℕ, U N) := by
      have h_rhs_tend : Filter.Tendsto
          (fun N : ℕ => (∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real (U N))
          Filter.atTop (𝓝 ((∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real (⋂ N : ℕ, U N))) :=
        tendsto_const_nhds.mul h_lim_U
      exact ge_of_tendsto h_rhs_tend (Filter.Eventually.of_forall h_bound_U)
    have h_accs_le : E.F.real (⋂ N : ℕ, U N) ≤ E.F.real accs := measureReal_mono h_inter_sub
    have hωs_pos : 0 < (∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real accs :=
      lt_of_lt_of_le hM_pos (h_bound_inter.trans (mul_le_mul_of_nonneg_left h_accs_le hu_ωs_nn))
    have hM_le_obj : M ≤ (∫ θ in stateSpace, E.u θ * ωs θ ∂E.G) * E.F.real accs :=
      h_bound_inter.trans (mul_le_mul_of_nonneg_left h_accs_le hu_ωs_nn)
    obtain ⟨A, hA_feas, hA_obj⟩ := pStar_dominates_proposalRule E hE hωs hωs_ic hωs_pos
    refine ⟨A, hA_feas, fun Θ₁ hΘ₁ => ?_⟩
    have h1 : E.J Θ₁ ≤ M := le_csSup hS_bdd ⟨Θ₁, hΘ₁, rfl⟩
    exact h1.trans (hM_le_obj.trans hA_obj)

private lemma exists_proposalRule_of_le_prior (E : Env) (hE : E.Standing)
    {μ : Measure ℝ} (hμ_le : μ ≤ E.G) :
    ∃ ω : ℝ → ℝ, IsProposalRule ω ∧
      ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ θ ∈ stateSpace, |f θ| ≤ C) →
        ∫ θ in stateSpace, f θ * ω θ ∂E.G = ∫ θ, f θ ∂μ := by
  have := hE.G_prob
  have hμ_ac : μ ≪ E.G := Measure.absolutelyContinuous_of_le hμ_le
  haveI : IsFiniteMeasure μ := isFiniteMeasure_of_le E.G hμ_le
  have h_rn : E.G.withDensity (μ.rnDeriv E.G) = μ := Measure.withDensity_rnDeriv_eq μ E.G hμ_ac
  have h_rn_le_one : ∀ᵐ θ ∂E.G, μ.rnDeriv E.G θ ≤ 1 := by
    have h_step : ∀ n : ℕ, E.G {θ | (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μ.rnDeriv E.G θ} = 0 := by
      intro n
      let c : ℝ≥0∞ := 1 + 1 / ((n : ℝ≥0∞) + 1)
      let Sn := {θ | c ≤ μ.rnDeriv E.G θ}
      have hSn : MeasurableSet Sn := measurableSet_le measurable_const (μ.measurable_rnDeriv E.G)
      have h_mul_le : c * E.G Sn ≤ E.G Sn := by
        have h1 : c * E.G Sn = ∫⁻ _ in Sn, c ∂E.G := by rw [setLIntegral_const]
        have h2 : ∫⁻ _ in Sn, c ∂E.G ≤ ∫⁻ θ in Sn, μ.rnDeriv E.G θ ∂E.G :=
          setLIntegral_mono' hSn fun _ hθ => hθ
        have h3 : ∫⁻ θ in Sn, μ.rnDeriv E.G θ ∂E.G = μ Sn := by
          have := withDensity_apply (μ := E.G) (μ.rnDeriv E.G) hSn
          rw [h_rn] at this
          exact this.symm
        exact h1.trans_le (h2.trans (h3.trans_le (hμ_le Sn)))
      by_contra h_ne
      have hc_gt : (1 : ℝ≥0∞) < c := by
        have h_pos : (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) := by
          rw [one_div, ENNReal.inv_pos]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
        simpa [c] using ENNReal.lt_add_right ENNReal.one_ne_top h_pos.ne'
      have h_lt := ENNReal.mul_lt_mul_right h_ne (measure_ne_top E.G Sn) hc_gt
      rw [mul_one, mul_comm (E.G Sn) c] at h_lt
      exact absurd h_mul_le (not_le_of_gt h_lt)
    have h_ae_sub : ∀ᵐ θ ∂E.G, ∀ n : ℕ, ¬ ((1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μ.rnDeriv E.G θ) :=
      ae_all_iff.mpr fun n => by
        rw [eventually_iff, mem_ae_iff]
        simpa [Set.compl_ofPred] using h_step n
    filter_upwards [h_ae_sub] with θ hθ
    by_contra h_gt
    rw [not_le] at h_gt
    by_cases htop : μ.rnDeriv E.G θ = ⊤
    · exact (hθ 0) (by rw [htop]; exact le_top)
    · have h_pos : 0 < (μ.rnDeriv E.G θ).toReal - 1 := by
        have h1 : (1 : ℝ) < (μ.rnDeriv E.G θ).toReal := by
          have := ENNReal.toReal_strict_mono htop h_gt
          simpa using this
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_pos
      have hn' : 1 + 1 / ((n : ℝ) + 1) ≤ (μ.rnDeriv E.G θ).toReal := by linarith
      have h_enn : (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) ≤ μ.rnDeriv E.G θ := by
        calc (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1)
            = ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (μ.rnDeriv E.G θ).toReal := ENNReal.ofReal_le_ofReal hn'
          _ = μ.rnDeriv E.G θ := ENNReal.ofReal_toReal htop
      exact (hθ n) h_enn
  let ω : ℝ → ℝ := stateSpace.indicator (fun θ => min 1 (μ.rnDeriv E.G θ).toReal)
  have hω : IsProposalRule ω := by
    refine ⟨?_, fun θ => ?_⟩
    · refine Measurable.indicator ?_ measurableSet_stateSpace
      exact measurable_const.min (μ.measurable_rnDeriv E.G).ennreal_toReal
    · by_cases hθ : θ ∈ stateSpace
      · simp only [ω, indicator_of_mem hθ]
        exact ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
      · simp only [ω, indicator_of_notMem hθ]
        exact ⟨le_rfl, zero_le_one⟩
  have h_ae_ω : ∀ᵐ θ ∂E.G, ENNReal.ofReal (ω θ) = μ.rnDeriv E.G θ := by
    filter_upwards [ae_mem_stateSpace E hE, h_rn_le_one] with θ hθ hle
    have h_eq : ω θ = (μ.rnDeriv E.G θ).toReal := by
      simp only [ω, indicator_of_mem hθ]
      exact min_eq_right (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle))
    rw [h_eq, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]
  let L₁ : Lp ℝ 1 E.G → ℝ := fun g => ∫ θ, g θ * ω θ ∂E.G
  let L₂ : Lp ℝ 1 E.G → ℝ := fun g => ∫ θ, g θ ∂μ
  have hL₁_cont : Continuous L₁ := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {g'} hg' => ?_⟩
    have h_sub : L₁ g' - L₁ g = L₁ (g' - g) := by
      dsimp only [L₁]
      rw [← integral_sub (lp1_mul_proposal_integrable E hE g' hω)
        (lp1_mul_proposal_integrable E hE g hω)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g' g] with θ hsub
      rw [← sub_mul]
      exact congrArg (· * ω θ) hsub.symm
    rw [Real.dist_eq, h_sub]
    exact lt_of_le_of_lt (abs_integral_mul_proposal_le E hE (g' - g) hω)
      (by simpa [dist_eq_norm] using hg')
  have h_int_μ : ∀ g : Lp ℝ 1 E.G, Integrable (g : ℝ → ℝ) μ := fun g =>
    (lp1_integrable E g).mono_measure hμ_le
  have hL₂_abs_le : ∀ g : Lp ℝ 1 E.G, |L₂ g| ≤ ‖g‖ := by
    intro g
    calc |∫ θ, g θ ∂μ| ≤ ∫ θ, |g θ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ θ, |g θ| ∂E.G :=
        integral_mono_measure hμ_le (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (lp1_integrable E g).abs
      _ = ‖g‖ := (lp1_norm_eq E g).symm
  have hL₂_cont : Continuous L₂ := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {g'} hg' => ?_⟩
    have h_sub : L₂ g' - L₂ g = L₂ (g' - g) := by
      dsimp only [L₂]
      rw [← integral_sub (h_int_μ g') (h_int_μ g)]
      refine integral_congr_ae ?_
      filter_upwards [hμ_ac (Lp.coeFn_sub g' g)] with θ hsub
      exact hsub.symm
    rw [Real.dist_eq, h_sub]
    exact lt_of_le_of_lt (hL₂_abs_le (g' - g)) (by simpa [dist_eq_norm] using hg')
  have hL₁_smul : ∀ (c : ℝ) (g : Lp ℝ 1 E.G), L₁ (c • g) = c * L₁ g := by
    intro c g
    dsimp only [L₁]
    have h_ae : ∀ᵐ θ ∂E.G, (c • g) θ * ω θ = c * (g θ * ω θ) := by
      filter_upwards [Lp.coeFn_smul c g] with θ hsmul
      rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae h_ae, integral_const_mul]
  have hL₂_smul : ∀ (c : ℝ) (g : Lp ℝ 1 E.G), L₂ (c • g) = c * L₂ g := by
    intro c g
    dsimp only [L₂]
    have h_ae : ∀ᵐ θ ∂μ, (c • g) θ = c * g θ := by
      filter_upwards [hμ_ac (Lp.coeFn_smul c g)] with θ hsmul
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae h_ae, integral_const_mul]
  have hL₁_add : ∀ g₁ g₂ : Lp ℝ 1 E.G, L₁ (g₁ + g₂) = L₁ g₁ + L₁ g₂ := by
    intro g₁ g₂
    dsimp only [L₁]
    rw [← integral_add (lp1_mul_proposal_integrable E hE g₁ hω)
      (lp1_mul_proposal_integrable E hE g₂ hω)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with θ hadd
    rw [← add_mul]
    exact congrArg (· * ω θ) hadd
  have hL₂_add : ∀ g₁ g₂ : Lp ℝ 1 E.G, L₂ (g₁ + g₂) = L₂ g₁ + L₂ g₂ := by
    intro g₁ g₂
    dsimp only [L₂]
    rw [← integral_add (h_int_μ g₁) (h_int_μ g₂)]
    refine integral_congr_ae ?_
    filter_upwards [hμ_ac (Lp.coeFn_add g₁ g₂)] with θ hadd
    exact hadd
  have h_eq_L : ∀ g : Lp ℝ 1 E.G, L₁ g = L₂ g := by
    intro g
    refine Lp.induction (E := ℝ) (p := 1) (μ := E.G) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (motive := fun g => L₁ g = L₂ g) ?_ ?_ ?_ g
    · intro c S hS hGS
      change L₁ (indicatorConstLp 1 hS hGS.ne c) = L₂ (indicatorConstLp 1 hS hGS.ne c)
      have h_scale : indicatorConstLp 1 hS hGS.ne c =
          c • indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ) := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := hGS.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ))] with θ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hθ : θ ∈ S <;> simp [hθ]
      have h_ind : L₁ (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) =
          L₂ (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) := by
        have h1 : L₁ (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) = (μ S).toReal := by
          dsimp only [L₁]
          have h_ae1 : ∀ᵐ θ ∂E.G, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ * ω θ =
              S.indicator ω θ := by
            filter_upwards [indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ))] with θ hcoe
            rw [hcoe]; by_cases hθ : θ ∈ S <;> simp [hθ]
          rw [integral_congr_ae h_ae1, integral_indicator hS]
          have h_nn : ∀ᵐ θ ∂(E.G.restrict S), 0 ≤ ω θ := Filter.Eventually.of_forall fun θ => (hω.2 θ).1
          have h_int_ω : Integrable ω (E.G.restrict S) :=
            (integrable_of_bounded_on_stateSpace E hE hω.1 ⟨1, fun θ _ => by
              rw [abs_of_nonneg (hω.2 θ).1]; exact (hω.2 θ).2⟩).integrableOn
          rw [integral_eq_lintegral_of_nonneg_ae h_nn h_int_ω.aestronglyMeasurable]
          rw [lintegral_congr_ae (ae_restrict_of_ae h_ae_ω)]
          have := withDensity_apply (μ := E.G) (μ.rnDeriv E.G) hS
          rw [h_rn] at this
          rw [this]
        have h2 : L₂ (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) = (μ S).toReal := by
          dsimp only [L₂]
          have h_ae2 : ∀ᵐ θ ∂μ, (indicatorConstLp 1 hS (measure_ne_top E.G S) (1 : ℝ)) θ =
              S.indicator (fun _ => (1 : ℝ)) θ :=
            hμ_ac (indicatorConstLp_coeFn (p := 1) (s := S) (hs := hS) (hμs := measure_ne_top E.G S) (c := (1 : ℝ)))
          rw [integral_congr_ae h_ae2, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
          rfl
        rw [h1, h2]
      rw [h_scale, hL₁_smul, hL₂_smul, h_ind]
    · intro f g hf_mem hg_mem _ hf hg
      rw [hL₁_add, hL₂_add, hf, hg]
    · exact isClosed_eq hL₁_cont hL₂_cont
  refine ⟨ω, hω, fun f hf_meas hf_bdd => ?_⟩
  obtain ⟨C, hC⟩ := hf_bdd
  let f₀ : ℝ → ℝ := stateSpace.indicator f
  have hf₀_meas : Measurable f₀ := hf_meas.indicator measurableSet_stateSpace
  have hf₀_memLp : MemLp f₀ 1 E.G := by
    refine MemLp.of_bound hf₀_meas.aestronglyMeasurable (max C 0) ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]
    by_cases hθ : θ ∈ stateSpace
    · simp only [f₀, indicator_of_mem hθ]; exact (hC θ hθ).trans (le_max_left _ _)
    · simp only [f₀, indicator_of_notMem hθ, abs_zero]; exact le_max_right _ _
  let g : Lp ℝ 1 E.G := hf₀_memLp.toLp f₀
  have hg_coe : ∀ᵐ θ ∂E.G, g θ = f₀ θ := hf₀_memLp.coeFn_toLp
  have h1 : ∫ θ in stateSpace, f θ * ω θ ∂E.G = L₁ g := by
    dsimp only [L₁]
    have h_ae : ∀ᵐ θ ∂E.G, f₀ θ * ω θ = g θ * ω θ := by
      filter_upwards [hg_coe] with θ hθ; rw [hθ]
    have h_int : Integrable (fun θ => f₀ θ * ω θ) E.G := by
      refine integrable_of_bounded_on_stateSpace E hE (hf₀_meas.mul hω.1) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul, abs_of_nonneg (hω.2 θ).1]
      calc |f₀ θ| * ω θ ≤ |f₀ θ| * 1 := mul_le_mul_of_nonneg_left (hω.2 θ).2 (abs_nonneg _)
        _ = |f θ| := by simp [f₀, hθ]
        _ ≤ C := hC θ hθ
        _ ≤ max C 0 := le_max_left _ _
    rw [← integral_congr_ae h_ae, ← integral_stateSpace_eq_integral E hE h_int]
    refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
    simp [f₀, hθ]
  have h2 : ∫ θ, f θ ∂μ = L₂ g := by
    dsimp only [L₂]
    have hμ_supp : ∀ᵐ θ ∂μ, θ ∈ stateSpace := by
      rw [Filter.Eventually, mem_ae_iff]
      exact measure_mono_null (fun _ h => h) (le_antisymm ((hμ_le stateSpaceᶜ).trans hE.G_supp.le) zero_le')
    have h_ae : ∀ᵐ θ ∂μ, f θ = g θ := by
      filter_upwards [hμ_ac hg_coe, hμ_supp] with θ hθ hmem
      rw [hθ]
      simp [f₀, hmem]
    exact integral_congr_ae h_ae
  rw [h1, h2, h_eq_L g]

private instance : MeasurableSingletonClass (ProbabilityMeasure ℝ) := by
  refine ⟨fun ψ₀ => ?_⟩
  have h_eq : ({ψ₀} : Set (ProbabilityMeasure ℝ)) =
      ⋂ q : ℚ, (fun ψ : ProbabilityMeasure ℝ => (ψ : Measure ℝ) (Iic (q : ℝ))) ⁻¹'
        {(ψ₀ : Measure ℝ) (Iic (q : ℝ))} := by
    ext ψ
    simp only [mem_singleton_iff, mem_iInter, mem_preimage]
    constructor
    · rintro rfl q; rfl
    · intro hq
      apply Subtype.ext
      refine Measure.ext_of_Iic (ψ : Measure ℝ) (ψ₀ : Measure ℝ) fun a => ?_
      choose q hqa using fun n : ℕ =>
        exists_rat_btwn (lt_add_of_pos_right a (one_div_pos.mpr (Nat.cast_add_one_pos n)))
      let r : ℕ → ℚ := fun n => Nat.rec (q 0) (fun k rk => min rk (q (k + 1))) n
      have hr_antitone : Antitone (fun n : ℕ => Iic (Rat.cast (r n) : ℝ)) := by
        refine antitone_nat_of_succ_le fun n => ?_
        refine Iic_subset_Iic.mpr ?_
        have hle : r (n + 1) ≤ r n := min_le_left _ _
        exact_mod_cast hle
      have hr_gt : ∀ n, a < (Rat.cast (r n) : ℝ) := by
        intro n
        induction n with
        | zero => exact (hqa 0).1
        | succ k ih =>
          change a < (Rat.cast (min (r k) (q (k + 1))) : ℝ)
          rw [Rat.cast_min]
          exact lt_min ih (hqa (k + 1)).1
      have hr_le : ∀ n, (Rat.cast (r n) : ℝ) ≤ a + 1 / ((n : ℝ) + 1) := by
        intro n
        cases n with
        | zero => exact (hqa 0).2.le
        | succ k =>
          change (Rat.cast (min (r k) (q (k + 1))) : ℝ) ≤ _
          rw [Rat.cast_min]
          exact (min_le_right _ _).trans (hqa (k + 1)).2.le
      have h_inter : Iic a = ⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ) := by
        ext x
        simp only [mem_iInter, mem_Iic]
        constructor
        · intro hx n; exact hx.trans (hr_gt n).le
        · intro hx
          by_contra hlt
          push Not at hlt
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          have h1 := hx N
          have h2 := hr_le N
          linarith
      have h1 : Filter.Tendsto (fun n : ℕ => (ψ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)))
          Filter.atTop (𝓝 ((ψ : Measure ℝ) (⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ)))) :=
        tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
          hr_antitone ⟨0, measure_ne_top _ _⟩
      have h2 : Filter.Tendsto (fun n : ℕ => (ψ₀ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)))
          Filter.atTop (𝓝 ((ψ₀ : Measure ℝ) (⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ)))) :=
        tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
          hr_antitone ⟨0, measure_ne_top _ _⟩
      have h_seq : (fun n : ℕ => (ψ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ))) =
          fun n : ℕ => (ψ₀ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)) := by
        funext n; exact hq (r n)
      rw [← h_inter] at h1 h2
      rw [h_seq] at h1
      exact tendsto_nhds_unique h1 h2
  rw [h_eq]
  refine MeasurableSet.iInter fun q => ?_
  exact (measurableSet_singleton _).preimage
    ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtype_coe)

private lemma basis_prob (U : Set (ProbabilityMeasure ℝ)) (hU : IsOpen U) {ψ : ProbabilityMeasure ℝ}
    (hψ : ψ ∈ U) :
    ∃ (I : Finset (BoundedContinuousFunction ℝ ℝ≥0)) (V : BoundedContinuousFunction ℝ ℝ≥0 → Set ℝ≥0),
      (∀ f ∈ I, IsOpen (V f)) ∧
      ψ ∈ (⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f) ∧
      (⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f) ⊆ U := by
  have h1 : IsInducing (fun (μ : ProbabilityMeasure ℝ) (f : BoundedContinuousFunction ℝ ℝ≥0) => μ.toWeakDualBCNN f) := by
    have ha : IsInducing (ProbabilityMeasure.toFiniteMeasure (Ω := ℝ)) :=
      (ProbabilityMeasure.toFiniteMeasure_isEmbedding ℝ).isInducing
    have hb : IsInducing (FiniteMeasure.toWeakDualBCNN (Ω := ℝ)) :=
      (FiniteMeasure.isEmbedding_toWeakDualBCNN ℝ).isInducing
    have hc : IsInducing (fun (x : WeakDual ℝ≥0 (BoundedContinuousFunction ℝ ℝ≥0)) (f : BoundedContinuousFunction ℝ ℝ≥0) => x f) := ⟨rfl⟩
    exact hc.comp (hb.comp ha)
  have hU_nhds : U ∈ nhds ψ := hU.mem_nhds hψ
  rw [h1.nhds_eq_comap, Filter.mem_comap] at hU_nhds
  rcases hU_nhds with ⟨W, hW_nhds, hW_sub⟩
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  rcases hW_nhds with ⟨I, V, hV_nhds, hV_sub⟩
  choose V' hV'_sub hV'_open hV'_mem using fun f => mem_nhds_iff.mp (hV_nhds f)
  refine ⟨I, V', fun f _ => hV'_open f, ?_, ?_⟩
  · simp only [mem_iInter, mem_preimage]
    intro f _
    exact hV'_mem f
  · intro μ hμ
    apply hW_sub
    apply hV_sub
    intro f hf
    simp only [mem_iInter, mem_preimage] at hμ
    exact hV'_sub f (hμ f hf)

private lemma eval_measurable (f : BoundedContinuousFunction ℝ ℝ≥0) :
    Measurable (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) := by
  have h_eq : (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) =
      fun μ : ProbabilityMeasure ℝ => (∫⁻ ω, ((f ω : ℝ≥0) : ENNReal) ∂(μ : Measure ℝ)).toNNReal := by
    funext μ
    exact ProbabilityMeasure.toWeakDualBCNN_apply μ f
  rw [h_eq]
  have hf : Measurable (fun ω : ℝ => ((f ω : ℝ≥0) : ENNReal)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  exact ((Measure.measurable_lintegral hf).comp measurable_subtype_coe).ennreal_toNNReal

private lemma s_supp_support_measurable_and_null (τ : Measure (ProbabilityMeasure ℝ)) :
    let S_supp : Set (ProbabilityMeasure ℝ) := {ψ | (ψ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0}
    MeasurableSet (S_supp ∩ τ.support) ∧ τ (S_supp \ τ.support) = 0 := by
  intro S_supp
  have hS_supp_meas : MeasurableSet S_supp :=
    (Measure.measurable_coe measurableSet_Icc.compl |>.comp measurable_subtype_coe)
      (measurableSet_singleton 0)
  have h_comp : IsCompact S_supp := by
    have h_tight : IsCompact {μ : ProbabilityMeasure ℝ | ∀ (_ : ℕ), μ (Icc (-1 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)} :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (u := fun _ => (0 : ℝ≥0)) (K := fun _ => Icc (-1 : ℝ) 1)
        tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inl inferInstance)
    have h_eq : S_supp = {μ : ProbabilityMeasure ℝ | ∀ (_ : ℕ), μ (Icc (-1 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)} := by
      ext μ
      simp only [mem_ofPred_eq, S_supp, forall_const, le_zero_iff]
      constructor
      · intro h
        rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        simpa using h
      · intro h
        have h' : ((μ (Icc (-1 : ℝ) 1)ᶜ : ℝ≥0) : ENNReal) = 0 := by simp [h]
        rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h'
    rw [h_eq]
    exact h_tight
  have : CompactSpace S_supp := isCompact_iff_compactSpace.mp h_comp
  have : SecondCountableTopology S_supp := inferInstance
  let good : Set (Set (ProbabilityMeasure ℝ)) :=
    {W | IsOpen W ∧ MeasurableSet W ∧ τ W = 0}
  have h_cover : ∀ ψ ∈ S_supp \ τ.support, ∃ W ∈ good, ψ ∈ W := by
    intro ψ ⟨_, hψ_not⟩
    rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hψ_not
    rcases hψ_not with ⟨s, hs_nhds, hs_null⟩
    rcases mem_nhds_iff.mp hs_nhds with ⟨U, hU_sub, hU_open, hψU⟩
    rcases basis_prob U hU_open hψU with ⟨I, V, hV_open, hψ_mem, hI_sub⟩
    let W : Set (ProbabilityMeasure ℝ) :=
      ⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f
    refine ⟨W, ⟨?_, ?_, ?_⟩, hψ_mem⟩
    · refine isOpen_biInter_finset fun f hf => ?_
      have h_cont : Continuous (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) :=
        (FiniteMeasure.continuous_testAgainstNN_eval f).comp
          (ProbabilityMeasure.toFiniteMeasure_continuous (Ω := ℝ))
      exact (hV_open f hf).preimage h_cont
    · refine Finset.measurableSet_biInter I fun f hf => ?_
      exact (hV_open f hf).measurableSet.preimage (eval_measurable f)
    · exact measure_mono_null (hI_sub.trans hU_sub) (hs_null _ Subset.rfl)
  let good_sub : Set (Set S_supp) := {A | ∃ W ∈ good, A = Subtype.val ⁻¹' W}
  have h_sub_open : ∀ A ∈ good_sub, IsOpen A := by
    rintro A ⟨W, hW, rfl⟩
    exact hW.1.preimage continuous_subtype_val
  rcases TopologicalSpace.isOpen_sUnion_countable good_sub h_sub_open with ⟨T, hT_count, hT_sub, hT_eq⟩
  have h_cov_sub : (Subtype.val ⁻¹' (S_supp \ τ.support) : Set S_supp) ⊆ ⋃₀ T := by
    rw [hT_eq]
    intro ⟨ψ, hψ⟩ h_in
    rcases h_cover ψ h_in with ⟨W, hW, hψW⟩
    exact ⟨Subtype.val ⁻¹' W, ⟨W, hW, rfl⟩, hψW⟩
  choose W_of hW_of_mem hW_of_eq using fun A (hA : A ∈ T) => hT_sub hA
  have : Countable T := hT_count.to_subtype
  let U₀ : Set (ProbabilityMeasure ℝ) := ⋃ A : T, W_of A.1 A.2
  have hU₀_meas : MeasurableSet U₀ := MeasurableSet.iUnion fun A => (hW_of_mem A.1 A.2).2.1
  have hU₀_null : τ U₀ = 0 := measure_iUnion_null fun A => (hW_of_mem A.1 A.2).2.2
  have h_diff_eq : S_supp \ τ.support = S_supp ∩ U₀ := by
    ext ψ
    constructor
    · intro ⟨hψS, hψ_not⟩
      refine ⟨hψS, ?_⟩
      have h_mem : (⟨ψ, hψS⟩ : S_supp) ∈ ⋃₀ T := h_cov_sub ⟨hψS, hψ_not⟩
      rcases h_mem with ⟨A, hAT, hψA⟩
      refine mem_iUnion.mpr ⟨⟨A, hAT⟩, ?_⟩
      have h_eq := hW_of_eq A hAT
      rw [h_eq] at hψA
      exact hψA
    · intro ⟨hψS, hψU₀⟩
      refine ⟨hψS, ?_⟩
      intro hψ_supp
      rcases mem_iUnion.mp hψU₀ with ⟨A, hψW⟩
      have h_null := (hW_of_mem A.1 A.2).2.2
      have h_open := (hW_of_mem A.1 A.2).1
      have h_not : ψ ∉ τ.support := Measure.notMem_support_iff.mpr
        (Filter.eventually_smallSets.mpr ⟨W_of A.1 A.2, h_open.mem_nhds hψW,
          fun _ hu => measure_mono_null hu h_null⟩)
      exact h_not hψ_supp
  have h_int_eq : S_supp ∩ τ.support = S_supp \ U₀ := by
    ext ψ
    have := congr_arg (ψ ∈ ·) h_diff_eq
    simp only [Set.mem_sdiff, mem_inter_iff] at this ⊢
    tauto
  rw [h_int_eq, h_diff_eq]
  exact ⟨hS_supp_meas.diff hU₀_meas, measure_mono_null inter_subset_right hU₀_null⟩

private lemma detTest_isTest_and_optimal (E : Env) (hE : E.Standing)
    {Θ₁ : Set ℝ} (hΘ₁ : E.SolvesPStar Θ₁) :
    ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
      E.IsOptimalOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨⟨hΘ₁_meas, hΘ₁_sub, hΘ₁_ic⟩, hΘ₁_max⟩ := hΘ₁
  let Θ₀ : Set ℝ := stateSpace \ Θ₁
  have hΘ₀_meas : MeasurableSet Θ₀ := measurableSet_stateSpace.diff hΘ₁_meas
  let ψ₁ : Posterior := condPost E.G Θ₁
  let ψ₀ : Posterior := condPost E.G Θ₀
  let τ : Measure Posterior := detTest E.G Θ₁
  have hτ_prob : IsProbabilityMeasure τ := by
    refine ⟨?_⟩
    have h_u : Θ₁ ∪ Θ₀ = stateSpace := union_diff_cancel hΘ₁_sub
    have h_d : Disjoint Θ₁ Θ₀ := disjoint_sdiff_self_right
    have h_ss : E.G stateSpace = 1 := by
      have h_add := measure_add_measure_compl measurableSet_stateSpace (μ := E.G)
      rw [hE.G_supp, add_zero, measure_univ] at h_add
      exact h_add
    have h_sum : E.G Θ₁ + E.G Θ₀ = 1 := by
      rw [← measure_union h_d hΘ₀_meas, h_u, h_ss]
    simp only [τ, detTest, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact h_sum
  have hτ_isTest : IsTest E.G τ := by
    refine ⟨hτ_prob, fun B hB => ?_⟩
    have h_meas_B : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real B) :=
      ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal
    have h_bd : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] →
        Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) μ := by
      intro μ _
      refine Integrable.of_bound h_meas_B.aestronglyMeasurable 1 ?_
      filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have : IsFiniteMeasure (E.G Θ₁ • Measure.dirac ψ₁) := ⟨by simp [measure_lt_top]⟩
    have : IsFiniteMeasure (E.G Θ₀ • Measure.dirac ψ₀) := ⟨by simp [measure_lt_top]⟩
    have h_int : ∫ ψ, (ψ : Measure ℝ).real B ∂τ =
        E.G.real Θ₁ * (ψ₁ : Measure ℝ).real B + E.G.real Θ₀ * (ψ₀ : Measure ℝ).real B := by
      dsimp only [τ, detTest]
      rw [integral_add_measure (h_bd _) (h_bd _), integral_smul_measure, integral_smul_measure,
        integral_dirac _ ψ₁, integral_dirac _ ψ₀, smul_eq_mul, smul_eq_mul]
      rfl
    have h_cond : ∀ (A : Set ℝ) (hA : MeasurableSet A),
        E.G.real A * ((condPost E.G A : Posterior) : Measure ℝ).real B = E.G.real (A ∩ B) := by
      intro A hA
      by_cases h0 : E.G A = 0
      · have h_sub0 : E.G (A ∩ B) = 0 := measure_mono_null inter_subset_left h0
        simp [Measure.real, h0, h_sub0]
      · have hnt : E.G A ≠ ⊤ := measure_ne_top E.G A
        have hcp : ((condPost E.G A : Posterior) : Measure ℝ) = E.G[|A] := by
          unfold condPost; simp [h0, hnt]
        rw [hcp]
        simp only [Measure.real, cond_apply hA]
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
        have hpos : (E.G A).toReal ≠ 0 := (ENNReal.toReal_pos h0 hnt).ne'
        field_simp [hpos]
    rw [h_int, h_cond Θ₁ hΘ₁_meas, h_cond Θ₀ hΘ₀_meas]
    have h_d : Disjoint (Θ₁ ∩ B) (Θ₀ ∩ B) := disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
    have h_u : (Θ₁ ∩ B) ∪ (Θ₀ ∩ B) = stateSpace ∩ B := by
      rw [← union_inter_distrib_right, union_diff_cancel hΘ₁_sub]
    have h_m := measureReal_union h_d (hΘ₀_meas.inter hB) (measure_ne_top E.G _) (measure_ne_top E.G _)
    rw [h_u] at h_m
    rw [← h_m]
    have h_compl : E.G (stateSpaceᶜ ∩ B) = 0 := measure_mono_null inter_subset_left hE.G_supp
    have h_split : B = (stateSpace ∩ B) ∪ (stateSpaceᶜ ∩ B) := by
      ext θ; by_cases hθ : θ ∈ stateSpace <;> simp [hθ]
    have h_d2 : Disjoint (stateSpace ∩ B) (stateSpaceᶜ ∩ B) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have h_m2 := measureReal_union h_d2 (measurableSet_stateSpace.compl.inter hB)
      (measure_ne_top E.G _) (measure_ne_top E.G _)
    rw [← h_split, show E.G.real (stateSpaceᶜ ∩ B) = 0 from by simp [Measure.real, h_compl], add_zero] at h_m2
    exact h_m2.symm
  have hτ_supp_sub : realizable τ ⊆ ({ψ₁, ψ₀} : Set Posterior) := by
    intro ψ hψ
    by_contra h_not
    have h_open : IsOpen ({ψ₁, ψ₀} : Set Posterior)ᶜ := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have h_meas : MeasurableSet ({ψ₁, ψ₀} : Set Posterior)ᶜ :=
      ((measurableSet_singleton ψ₁).union (measurableSet_singleton ψ₀)).compl
    have h_zero : τ ({ψ₁, ψ₀} : Set Posterior)ᶜ = 0 := by
      have h1 : ψ₁ ∉ ({ψ₁, ψ₀} : Set Posterior)ᶜ := fun h => h (Or.inl rfl)
      have h2 : ψ₀ ∉ ({ψ₁, ψ₀} : Set Posterior)ᶜ := fun h => h (Or.inr rfl)
      simp [τ, detTest, Θ₀, ψ₁, ψ₀, Measure.dirac_apply' _ h_meas, h1, h2]
    exact (Measure.notMem_support_iff.mpr (Filter.eventually_smallSets.mpr
      ⟨({ψ₁, ψ₀} : Set Posterior)ᶜ, h_open.mem_nhds h_not, fun _ hu => measure_mono_null hu h_zero⟩)) hψ
  have h_empty_feas : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  have hJ_nn : 0 ≤ E.J Θ₁ := by
    have h0 : E.J ∅ = 0 := by simp [Env.J]
    rw [← h0]
    exact hΘ₁_max ∅ h_empty_feas
  have h_opt_bound : ∀ τ' P', E.IsFeasibleOutcome τ' P' → E.value τ' P' ≤ E.J Θ₁ := by
    intro τ' P' hτ'P'
    obtain ⟨τ₂, P₂, hτ₂_feas, hτ₂_bin, hP₂_card, h_val_le⟩ := UnanimousConsent.theorem_1 E hE τ' P' hτ'P'
    refine h_val_le.trans ?_
    by_cases h_val_nonpos : E.value τ₂ P₂ ≤ 0
    · exact h_val_nonpos.trans hJ_nn
    · push Not at h_val_nonpos
      let R : Set Posterior := realizable τ₂
      have hτ₂_prob := hτ₂_feas.1.1
      let S_supp : Set Posterior := {ψ | (ψ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0}
      have hS_supp_meas : MeasurableSet S_supp :=
        (Measure.measurable_coe measurableSet_Icc.compl |>.comp measurable_subtype_coe)
          (measurableSet_singleton 0)
      have hS_supp_compl : τ₂ S_suppᶜ = 0 := by
        have h_test_c := hτ₂_feas.1.2 stateSpaceᶜ measurableSet_stateSpace.compl
        have h_gc : E.G.real stateSpaceᶜ = 0 := by simp [Measure.real, hE.G_supp]
        rw [h_gc] at h_test_c
        have h_meas_c : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) :=
          ((Measure.measurable_coe measurableSet_stateSpace.compl).comp measurable_subtype_coe).ennreal_toReal
        have h_int_c : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) τ₂ := by
          refine Integrable.of_bound h_meas_c.aestronglyMeasurable 1 ?_
          filter_upwards with ψ
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        have h_nn_c : (0 : Posterior → ℝ) ≤ fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ :=
          fun _ => measureReal_nonneg
        have h_ae0 : ∀ᵐ (ψ : Posterior) ∂τ₂, (ψ : Measure ℝ).real stateSpaceᶜ = 0 :=
          (integral_eq_zero_iff_of_nonneg h_nn_c h_int_c).mp h_test_c
        have h_ae_mem : ∀ᵐ ψ ∂τ₂, ψ ∈ S_supp := by
          filter_upwards [h_ae0] with ψ hψ
          change (ψ : Measure ℝ) stateSpaceᶜ = 0
          by_contra hne
          exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne' hψ
        exact ae_iff.mp h_ae_mem
      have hR_compl : τ₂ Rᶜ = 0 := by
        have h_sub_compl : Rᶜ ⊆ S_suppᶜ ∪ (S_supp \ R) := by
          intro ψ hψ
          by_cases hS : ψ ∈ S_supp
          · exact Or.inr ⟨hS, hψ⟩
          · exact Or.inl hS
        have h_le : τ₂ Rᶜ ≤ τ₂ S_suppᶜ + τ₂ (S_supp \ R) :=
          (measure_mono h_sub_compl).trans (measure_union_le _ _)
        have h_sr : τ₂ (S_supp \ R) = 0 := (s_supp_support_measurable_and_null τ₂).2
        rw [hS_supp_compl, h_sr, zero_add] at h_le
        exact le_antisymm h_le bot_le
      have hR_fin : R.Finite := Set.encard_lt_top_iff.mp (hτ₂_bin.trans_lt (WithTop.coe_lt_top 2))
      have hR_meas : MeasurableSet R := hR_fin.measurableSet
      have h_res_R : τ₂.restrict R = τ₂ := by
        ext S hS
        rw [Measure.restrict_apply hS]
        refine le_antisymm (measure_mono inter_subset_left) ?_
        have h_split : τ₂ S = τ₂ (S ∩ R) + τ₂ (S ∩ Rᶜ) := by
          rw [← measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right) (hS.inter hR_meas.compl)]
          congr 1; ext ψ; by_cases h : ψ ∈ R <;> simp [h]
        rw [h_split, measure_mono_null inter_subset_right hR_compl, add_zero]
      have hPR_ne : (P₂ ∩ R).Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have h_zero : E.value τ₂ P₂ = 0 := by
          dsimp only [Env.value, valueWith]
          rw [← h_res_R]
          refine setIntegral_eq_zero_of_forall_eq_zero fun ψ hψ => ?_
          have h_not : ψ ∉ P₂ := fun h => by
            have : ψ ∈ P₂ ∩ R := ⟨h, hψ⟩
            rw [h_empty] at this; exact this
          simp [onPath, h_not]
        rw [h_zero] at h_val_nonpos
        exact h_val_nonpos.false
      obtain ⟨ψ₁', hψ₁'_mem⟩ := hPR_ne
      have hPR_eq : P₂ ∩ R = {ψ₁'} := by
        ext ψ
        constructor
        · intro hψ
          exact Set.mem_singleton_iff.mpr (Set.encard_le_one_iff.mp hP₂_card ψ ψ₁' hψ hψ₁'_mem)
        · intro hψ
          rw [Set.mem_singleton_iff.mp hψ]
          exact hψ₁'_mem
      have hψ₁'_P : ψ₁' ∈ P₂ := hψ₁'_mem.1
      have hψ₁'_R : ψ₁' ∈ R := hψ₁'_mem.2
      have h_diff_card : (R \ {ψ₁'}).encard ≤ 1 := by
        have h_add := Set.encard_diff_singleton_add_one hψ₁'_R
        have h_bin : R.encard ≤ 2 := hτ₂_bin
        have h_le : (R \ {ψ₁'}).encard + 1 ≤ 1 + 1 := h_add.trans_le h_bin
        exact ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤) |>.mp h_le
      by_cases h_diff_em : R \ {ψ₁'} = ∅
      · have hR_eq : R = {ψ₁'} := by
          ext ψ
          constructor
          · intro hψ
            by_contra hne
            have : ψ ∈ R \ {ψ₁'} := ⟨hψ, hne⟩
            rw [h_diff_em] at this; exact this
          · intro hψ; rw [Set.mem_singleton_iff.mp hψ]; exact hψ₁'_R
        have hτ₂_eq : τ₂ = Measure.dirac ψ₁' := by
          ext S hS
          conv_lhs => rw [← h_res_R]
          rw [Measure.restrict_apply hS, hR_eq, Measure.dirac_apply' _ hS]
          by_cases hψ : ψ₁' ∈ S
          · have h_one : τ₂ {ψ₁'} = 1 := by
              have := measure_add_measure_compl hR_meas (μ := τ₂)
              rw [hR_compl, add_zero, measure_univ, hR_eq] at this
              exact this
            rw [show S ∩ {ψ₁'} = {ψ₁'} by ext x; simp [hψ], h_one]
            simp [hψ]
          · rw [show S ∩ {ψ₁'} = ∅ by ext x; simp [hψ], measure_empty]
            simp [hψ]
        have hG_eq_ψ₁ : E.G = (ψ₁' : Measure ℝ) := by
          ext B hB
          have h_test := hτ₂_feas.1.2 B hB
          rw [hτ₂_eq, integral_dirac _ ψ₁'] at h_test
          dsimp only [Measure.real] at h_test
          rw [← ENNReal.ofReal_toReal (measure_ne_top E.G B),
            ← ENNReal.ofReal_toReal (measure_ne_top (ψ₁' : Measure ℝ) B), h_test]
        have h_val_eq : E.value τ₂ P₂ = E.J stateSpace := by
          dsimp only [Env.value, valueWith, Env.J]
          rw [hτ₂_eq, integral_dirac _ ψ₁']
          simp only [onPath, indicator_of_mem hψ₁'_P, meanPayoff, acceptProb, agentGain]
          rw [← hG_eq_ψ₁, integral_stateSpace_eq_integral E hE
            (integrable_of_bounded_on_stateSpace E hE hE.u_meas hE.u_bdd)]
          congr 2
          ext l
          simp only [mem_setOf_eq]
          refine and_congr_right fun hl => ?_
          obtain ⟨C_v, hCv⟩ := hE.v_bdd
          have hv_int : Integrable (fun θ => E.v θ l) E.G :=
            integrable_of_bounded_on_stateSpace E hE
              (hE.v_meas.comp (measurable_id.prodMk measurable_const)) ⟨C_v, fun θ hθ => hCv θ hθ l hl⟩
          rw [integral_stateSpace_eq_integral E hE hv_int]
        have h_ss_feas : E.PStarFeasible stateSpace :=
          ⟨measurableSet_stateSpace, subset_rfl, fun _ => by simp⟩
        exact h_val_eq ▸ hΘ₁_max stateSpace h_ss_feas
      · obtain ⟨ψ₀', hψ₀'_mem⟩ := Set.nonempty_iff_ne_empty.mpr h_diff_em
        have h_diff_eq : R \ {ψ₁'} = {ψ₀'} := by
          ext ψ
          constructor
          · intro hψ
            exact Set.mem_singleton_iff.mpr (Set.encard_le_one_iff.mp h_diff_card ψ ψ₀' hψ hψ₀'_mem)
          · intro hψ
            rw [Set.mem_singleton_iff.mp hψ]
            exact hψ₀'_mem
        have hψ₀'_R : ψ₀' ∈ R := hψ₀'_mem.1
        have h_ne : ψ₀' ≠ ψ₁' := hψ₀'_mem.2
        have hψ₀'_notP : ψ₀' ∉ P₂ := fun h => h_ne (Set.mem_singleton_iff.mp (hPR_eq ▸ ⟨h, hψ₀'_R⟩))
        have hR_eq : R = {ψ₁', ψ₀'} := by
          ext ψ
          simp only [mem_insert_iff, mem_singleton_iff]
          constructor
          · intro hψ
            by_cases h1 : ψ = ψ₁'
            · exact Or.inl h1
            · have : ψ ∈ R \ {ψ₁'} := ⟨hψ, h1⟩
              rw [h_diff_eq, mem_singleton_iff] at this
              exact Or.inr this
          · rintro (rfl | rfl)
            · exact hψ₁'_R
            · exact hψ₀'_R
        have hτ₂_eq : τ₂ = τ₂ {ψ₁'} • Measure.dirac ψ₁' + τ₂ {ψ₀'} • Measure.dirac ψ₀' := by
          ext S hS
          conv_lhs => rw [← h_res_R]
          rw [Measure.restrict_apply hS, Measure.add_apply, Measure.smul_apply,
            Measure.smul_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul]
          have h_split : S ∩ R = (S ∩ {ψ₁'}) ∪ (S ∩ {ψ₀'}) := by
            rw [hR_eq]
            ext x; simp [and_or_left]
          have h_disj : Disjoint (S ∩ {ψ₁'}) (S ∩ {ψ₀'}) := by
            rw [disjoint_left]
            rintro x ⟨_, hx1⟩ ⟨_, hx0⟩
            exact h_ne (hx0.symm.trans hx1)
          rw [h_split, measure_union h_disj (hS.inter (measurableSet_singleton ψ₀'))]
          by_cases h1 : ψ₁' ∈ S <;> by_cases h0 : ψ₀' ∈ S
          · rw [show S ∩ {ψ₁'} = {ψ₁'} by ext x; simp [h1],
              show S ∩ {ψ₀'} = {ψ₀'} by ext x; simp [h0]]
            simp [h1, h0]
          · rw [show S ∩ {ψ₁'} = {ψ₁'} by ext x; simp [h1],
              show S ∩ {ψ₀'} = ∅ by ext x; simp [h0]]
            simp [h1, h0]
          · rw [show S ∩ {ψ₁'} = ∅ by ext x; simp [h1],
              show S ∩ {ψ₀'} = {ψ₀'} by ext x; simp [h0]]
            simp [h1, h0]
          · rw [show S ∩ {ψ₁'} = ∅ by ext x; simp [h1],
              show S ∩ {ψ₀'} = ∅ by ext x; simp [h0]]
            simp [h1, h0]
        have h_val_eq : E.value τ₂ P₂ = τ₂.real {ψ₁'} * (meanPayoff E.u ψ₁' * acceptProb E ψ₁') := by
          dsimp only [Env.value, valueWith]
          let c_op : ℝ := meanPayoff E.u ψ₁' * acceptProb E ψ₁'
          let g_op : Posterior → ℝ := ({ψ₁'} : Set Posterior).indicator (fun _ => c_op)
          have h_congr : ∫ ψ, onPath (meanPayoff E.u) (acceptProb E) P₂ ψ ∂τ₂ = ∫ ψ, g_op ψ ∂τ₂ := by
            refine integral_congr_ae ?_
            have h_ae_R : ∀ᵐ ψ ∂τ₂, ψ ∈ R := ae_iff.mpr hR_compl
            filter_upwards [h_ae_R] with ψ hψR
            rw [hR_eq] at hψR
            rcases hψR with rfl | rfl
            · simp [onPath, g_op, hψ₁'_P, c_op]
            · simp [onPath, g_op, hψ₀'_notP, h_ne]
          have h_int_d : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] → Integrable g_op μ := by
            intro μ _
            refine Integrable.of_bound
              (measurable_const.indicator (measurableSet_singleton ψ₁')).aestronglyMeasurable |c_op| ?_
            filter_upwards with ψ
            by_cases hψ : ψ = ψ₁'
            · subst hψ; simp [g_op, Real.norm_eq_abs]
            · simp [g_op, hψ]
          have : IsFiniteMeasure (τ₂ {ψ₁'} • Measure.dirac ψ₁') := ⟨by simp [measure_lt_top]⟩
          have : IsFiniteMeasure (τ₂ {ψ₀'} • Measure.dirac ψ₀') := ⟨by simp [measure_lt_top]⟩
          rw [h_congr]
          conv_lhs => rw [hτ₂_eq]
          rw [integral_add_measure (h_int_d _) (h_int_d _),
            integral_smul_measure, integral_smul_measure,
            integral_dirac _ ψ₁', integral_dirac _ ψ₀', smul_eq_mul, smul_eq_mul]
          simp only [g_op, indicator_of_mem (mem_singleton ψ₁'),
            indicator_of_notMem (fun h => h_ne (mem_singleton_iff.mp h)), mul_zero, add_zero, c_op]
          rfl
        have hτ₁_pos : 0 < τ₂.real {ψ₁'} := by
          rw [h_val_eq] at h_val_nonpos
          by_contra h_le
          have h0 : τ₂.real {ψ₁'} = 0 := le_antisymm (not_lt.mp h_le) measureReal_nonneg
          rw [h0, zero_mul] at h_val_nonpos
          exact h_val_nonpos.false
        have h_q₁_pos : 0 < acceptProb E ψ₁' := by
          rw [h_val_eq] at h_val_nonpos
          by_contra h_le
          have h0 : acceptProb E ψ₁' = 0 := le_antisymm (not_lt.mp h_le) measureReal_nonneg
          rw [h0, mul_zero, mul_zero] at h_val_nonpos
          exact h_val_nonpos.false
        have hm₀_nonpos : meanPayoff E.u ψ₀' ≤ 0 := by
          have h_tr := hτ₂_feas.2.2 ψ₀' hψ₀'_R ψ₁' hψ₁'_R
          dsimp only [deviation, onPath] at h_tr
          rw [indicator_of_mem hψ₁'_P, indicator_of_notMem hψ₀'_notP] at h_tr
          have h_mul : meanPayoff E.u ψ₀' * acceptProb E ψ₁' ≤ 0 := le_trans (le_max_right _ _) h_tr
          by_contra h_gt
          push Not at h_gt
          exact h_mul.not_gt (mul_pos h_gt h_q₁_pos)
        let μ₁ : Measure ℝ := τ₂ {ψ₁'} • (ψ₁' : Measure ℝ)
        let μ₀ : Measure ℝ := τ₂ {ψ₀'} • (ψ₀' : Measure ℝ)
        have hG_eq_sum : E.G = μ₁ + μ₀ := by
          ext B hB
          have h_test := hτ₂_feas.1.2 B hB
          have h_meas_B : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real B) :=
            ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal
          have h_bd : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] →
              Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) μ := by
            intro μ _
            refine Integrable.of_bound h_meas_B.aestronglyMeasurable 1 ?_
            filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
          have : IsFiniteMeasure (τ₂ {ψ₁'} • Measure.dirac ψ₁') := ⟨by simp [measure_lt_top]⟩
          have : IsFiniteMeasure (τ₂ {ψ₀'} • Measure.dirac ψ₀') := ⟨by simp [measure_lt_top]⟩
          have h_int_eq : ∫ ψ, (ψ : Measure ℝ).real B ∂τ₂ =
              τ₂.real {ψ₁'} * (ψ₁' : Measure ℝ).real B + τ₂.real {ψ₀'} * (ψ₀' : Measure ℝ).real B := by
            conv_lhs => rw [hτ₂_eq]
            rw [integral_add_measure (h_bd _) (h_bd _), integral_smul_measure, integral_smul_measure,
              integral_dirac _ ψ₁', integral_dirac _ ψ₀', smul_eq_mul, smul_eq_mul]
            rfl
          rw [h_int_eq] at h_test
          have h1 : E.G B = ENNReal.ofReal (E.G.real B) := (ENNReal.ofReal_toReal (measure_ne_top E.G B)).symm
          have h2 : (μ₁ + μ₀) B = ENNReal.ofReal ((τ₂ {ψ₁'}).toReal * ((ψ₁' : Measure ℝ) B).toReal +
              (τ₂ {ψ₀'}).toReal * ((ψ₀' : Measure ℝ) B).toReal) := by
            rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
              ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
              ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top τ₂ {ψ₁'}),
              ENNReal.ofReal_toReal (measure_ne_top (ψ₁' : Measure ℝ) B),
              ENNReal.ofReal_toReal (measure_ne_top τ₂ {ψ₀'}),
              ENNReal.ofReal_toReal (measure_ne_top (ψ₀' : Measure ℝ) B)]
          simp only [Measure.real] at h_test h1
          rw [h1, h2, h_test]
        have hμ₁_le : μ₁ ≤ E.G := by
          rw [hG_eq_sum]
          exact Measure.le_iff.mpr fun _ _ => le_self_add
        obtain ⟨ω, hω, hω_int⟩ := exists_proposalRule_of_le_prior E hE hμ₁_le
        have h_u_ω : ∫ θ in stateSpace, E.u θ * ω θ ∂E.G = τ₂.real {ψ₁'} * meanPayoff E.u ψ₁' := by
          rw [hω_int E.u hE.u_meas hE.u_bdd]
          dsimp only [μ₁, meanPayoff]
          rw [integral_smul_measure, smul_eq_mul]
          rfl
        have h_u_ic : ∫ θ in stateSpace, E.u θ * (1 - ω θ) ∂E.G ≤ 0 := by
          have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
          obtain ⟨C_u, hCu⟩ := hE.u_bdd
          have hω_int_u : IntegrableOn (fun θ => E.u θ * ω θ) stateSpace E.G := by
            refine integrableOn_stateSpace_of_bounded (hE.u_meas.mul hω.1) ⟨max C_u 0, fun θ hθ => ?_⟩
            rw [abs_mul, abs_of_nonneg (hω.2 θ).1]
            calc |E.u θ| * ω θ ≤ |E.u θ| * 1 := mul_le_mul_of_nonneg_left (hω.2 θ).2 (abs_nonneg _)
              _ = |E.u θ| := mul_one _
              _ ≤ C_u := hCu θ hθ
              _ ≤ max C_u 0 := le_max_left _ _
          have h_sub : ∫ θ in stateSpace, E.u θ * (1 - ω θ) ∂E.G =
              ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in stateSpace, E.u θ * ω θ ∂E.G := by
            have h_eq : (fun θ => E.u θ * (1 - ω θ)) = fun θ => E.u θ - E.u θ * ω θ := by ext θ; ring
            rw [h_eq, integral_sub hu_int hω_int_u]
          have h_int_u_full : ∫ θ in stateSpace, E.u θ ∂E.G = ∫ θ, E.u θ ∂E.G :=
            integral_stateSpace_eq_integral E hE
              (integrable_of_bounded_on_stateSpace E hE hE.u_meas hE.u_bdd)
          have h_int_μ₁ : Integrable E.u μ₁ :=
            (integrable_of_bounded_on_stateSpace E hE hE.u_meas hE.u_bdd).mono_measure hμ₁_le
          have hμ₀_le : μ₀ ≤ E.G := by rw [hG_eq_sum]; exact Measure.le_iff.mpr fun _ _ => le_add_self
          have h_int_μ₀ : Integrable E.u μ₀ :=
            (integrable_of_bounded_on_stateSpace E hE hE.u_meas hE.u_bdd).mono_measure hμ₀_le
          have h_sum_u : ∫ θ, E.u θ ∂E.G = τ₂.real {ψ₁'} * meanPayoff E.u ψ₁' +
              τ₂.real {ψ₀'} * meanPayoff E.u ψ₀' := by
            rw [hG_eq_sum, integral_add_measure h_int_μ₁ h_int_μ₀]
            dsimp only [μ₁, μ₀, meanPayoff]
            rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
            rfl
          rw [h_sub, h_int_u_full, h_sum_u, h_u_ω]
          have : (τ₂.real {ψ₁'} * meanPayoff E.u ψ₁' + τ₂.real {ψ₀'} * meanPayoff E.u ψ₀') -
              τ₂.real {ψ₁'} * meanPayoff E.u ψ₁' = τ₂.real {ψ₀'} * meanPayoff E.u ψ₀' := by ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hm₀_nonpos
        have h_acc_eq : acceptProb E ψ₁' =
            E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G} := by
          dsimp only [acceptProb, agentGain]
          congr 1
          ext l
          simp only [mem_setOf_eq]
          refine and_congr_right fun hl => ?_
          obtain ⟨C_v, hCv⟩ := hE.v_bdd
          rw [hω_int (fun θ => E.v θ l) (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ l hl⟩]
          have h_sm : ∫ θ, E.v θ l ∂μ₁ = τ₂.real {ψ₁'} * ∫ θ, E.v θ l ∂(ψ₁' : Measure ℝ) := by
            dsimp only [μ₁]; rw [integral_smul_measure, smul_eq_mul]; rfl
          rw [h_sm]
          constructor
          · intro h0; exact mul_nonneg hτ₁_pos.le h0
          · intro h0; exact nonneg_of_mul_nonneg_right h0 hτ₁_pos
        have hω_pos : 0 < (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) *
            E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G} := by
          rw [h_u_ω, ← h_acc_eq]
          linarith [show τ₂.real {ψ₁'} * meanPayoff E.u ψ₁' * acceptProb E ψ₁' = E.value τ₂ P₂ by
            rw [h_val_eq]; ring]
        obtain ⟨A, hA_feas, hA_obj⟩ := pStar_dominates_proposalRule E hE hω h_u_ic hω_pos
        rw [h_val_eq]
        have h_eq_lhs : τ₂.real {ψ₁'} * (meanPayoff E.u ψ₁' * acceptProb E ψ₁') =
            (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) *
              E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G} := by
          rw [h_u_ω, ← h_acc_eq, mul_assoc]
        rw [h_eq_lhs]
        exact hA_obj.trans (hΘ₁_max A hA_feas)
  have h_cond_int : ∀ (A : Set ℝ) (hA : E.G A ≠ 0) (f : ℝ → ℝ),
      ∫ θ, f θ ∂((condPost E.G A : Posterior) : Measure ℝ) =
        (E.G.real A)⁻¹ * ∫ θ in A, f θ ∂E.G := by
    intro A hA f
    have hnt : E.G A ≠ ⊤ := measure_ne_top E.G A
    have hcp : ((condPost E.G A : Posterior) : Measure ℝ) = E.G[|A] := by
      unfold condPost; simp [hA, hnt]
    rw [hcp]
    dsimp only [ProbabilityTheory.cond]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  by_cases h_pos : 0 < ∫ θ in Θ₁, E.u θ ∂E.G ∧ 0 < E.G Θ₁
  · obtain ⟨hu_pos, hG_pos⟩ := h_pos
    have hG_ne0 : E.G Θ₁ ≠ 0 := hG_pos.ne'
    have hG_real_pos : 0 < E.G.real Θ₁ := ENNReal.toReal_pos hG_ne0 (measure_ne_top E.G Θ₁)
    have hm₁_pos : 0 < meanPayoff E.u ψ₁ := by
      dsimp only [meanPayoff, ψ₁]
      rw [h_cond_int Θ₁ hG_ne0 E.u]
      exact mul_pos (inv_pos.mpr hG_real_pos) hu_pos
    have hτ_trust : E.IsTrustworthy τ {ψ₁} := by
      intro ψ hψ ψt hψt
      have hψ_mem := hτ_supp_sub hψ
      have hψt_mem := hτ_supp_sub hψt
      by_cases hG₀ : E.G Θ₀ = 0
      · have h_sub_sing : realizable τ ⊆ ({ψ₁} : Set Posterior) := by
          intro ψ' hψ'
          by_contra h_not
          have h_open : IsOpen ({ψ₁} : Set Posterior)ᶜ := isClosed_singleton.isOpen_compl
          have h_meas : MeasurableSet ({ψ₁} : Set Posterior)ᶜ := (measurableSet_singleton ψ₁).compl
          have h_zero : τ ({ψ₁} : Set Posterior)ᶜ = 0 := by
            have h1 : ψ₁ ∉ ({ψ₁} : Set Posterior)ᶜ := fun h => h rfl
            simp [τ, detTest, Θ₀, ψ₁, hG₀, Measure.dirac_apply' _ h_meas, h1]
          exact (Measure.notMem_support_iff.mpr (Filter.eventually_smallSets.mpr
            ⟨({ψ₁} : Set Posterior)ᶜ, h_open.mem_nhds h_not, fun _ hu => measure_mono_null hu h_zero⟩)) hψ'
        have r1 := h_sub_sing hψ
        have r2 := h_sub_sing hψt
        rw [Set.mem_singleton_iff] at r1 r2
        subst r1; subst r2
        simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁)]
        exact max_le (mul_nonneg hm₁_pos.le measureReal_nonneg) le_rfl
      · have hG₀_real_pos : 0 < E.G.real Θ₀ := ENNReal.toReal_pos hG₀ (measure_ne_top E.G Θ₀)
        have hΘ₁_ne : Θ₁ ≠ ∅ := by intro h; rw [h, measure_empty] at hG_ne0; exact hG_ne0 rfl
        have hm₀_nonpos : meanPayoff E.u ψ₀ ≤ 0 := by
          dsimp only [meanPayoff, ψ₀]
          rw [h_cond_int Θ₀ hG₀ E.u]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hG₀_real_pos).le (hΘ₁_ic hΘ₁_ne)
        have h_ne : ψ₀ ≠ ψ₁ := fun h => by rw [h] at hm₀_nonpos; linarith
        rcases hψ_mem with rfl | rfl <;> rcases hψt_mem with rfl | rfl
        · simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁)]
          exact max_le (mul_nonneg hm₁_pos.le measureReal_nonneg) le_rfl
        · simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁),
            indicator_of_notMem (fun h => h_ne (mem_singleton_iff.mp h)), mul_zero, max_self]
          exact mul_nonneg hm₁_pos.le measureReal_nonneg
        · simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁),
            indicator_of_notMem (fun h => h_ne (mem_singleton_iff.mp h))]
          exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg hm₀_nonpos measureReal_nonneg)
        · simp only [deviation, onPath,
            indicator_of_notMem (fun h => h_ne (mem_singleton_iff.mp h)), mul_zero, max_self, le_rfl]
    have h_val_eq : E.value τ {ψ₁} = E.J Θ₁ := by
      dsimp only [Env.value, valueWith, τ, detTest]
      let c_val : ℝ := meanPayoff E.u ψ₁ * acceptProb E ψ₁
      let g_val : Posterior → ℝ := ({ψ₁} : Set Posterior).indicator (fun _ => c_val)
      have h_eq_g : onPath (meanPayoff E.u) (acceptProb E) {ψ₁} = g_val := by
        ext ψ
        by_cases hψ : ψ = ψ₁
        · subst hψ; simp [onPath, g_val, c_val]
        · simp [onPath, g_val, hψ]
      have h_int_d : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] → Integrable g_val μ := by
        intro μ _
        refine Integrable.of_bound
          (measurable_const.indicator (measurableSet_singleton ψ₁)).aestronglyMeasurable |c_val| ?_
        filter_upwards with ψ
        by_cases hψ : ψ = ψ₁
        · subst hψ; simp [g_val, Real.norm_eq_abs]
        · simp [g_val, hψ]
      have : IsFiniteMeasure (E.G Θ₁ • Measure.dirac ψ₁) := ⟨by simp [measure_lt_top]⟩
      have : IsFiniteMeasure (E.G Θ₀ • Measure.dirac ψ₀) := ⟨by simp [measure_lt_top]⟩
      rw [h_eq_g, integral_add_measure (h_int_d _) (h_int_d _),
        integral_smul_measure, integral_smul_measure,
        integral_dirac _ ψ₁, integral_dirac _ ψ₀, smul_eq_mul, smul_eq_mul]
      have h_u_term : E.G.real Θ₁ * meanPayoff E.u ψ₁ = ∫ θ in Θ₁, E.u θ ∂E.G := by
        dsimp only [meanPayoff, ψ₁]
        rw [h_cond_int Θ₁ hG_ne0 E.u]
        field_simp [hG_real_pos.ne']
      have h_acc_eq : acceptProb E ψ₁ = E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
        dsimp only [acceptProb, agentGain, ψ₁]
        congr 1
        ext l
        simp only [mem_ofPred_eq]
        refine and_congr_right fun _ => ?_
        rw [h_cond_int Θ₁ hG_ne0 (fun θ => E.v θ l)]
        constructor
        · intro h0; exact nonneg_of_mul_nonneg_right h0 (inv_pos.mpr hG_real_pos)
        · intro h0; exact mul_nonneg (inv_pos.mpr hG_real_pos).le h0
      by_cases hG₀ : E.G Θ₀ = 0
      · have h_r0 : (E.G Θ₀).toReal = 0 := by simp [hG₀]
        simp only [Θ₀] at h_r0
        rw [h_r0, zero_mul, add_zero]
        simp only [g_val, indicator_of_mem (mem_singleton ψ₁)]
        change E.G.real Θ₁ * (meanPayoff E.u ψ₁ * acceptProb E ψ₁) = E.J Θ₁
        rw [← mul_assoc, h_u_term, h_acc_eq]
        rfl
      · have hG₀_real_pos : 0 < E.G.real Θ₀ := ENNReal.toReal_pos hG₀ (measure_ne_top E.G Θ₀)
        have hΘ₁_ne : Θ₁ ≠ ∅ := by intro h; rw [h, measure_empty] at hG_ne0; exact hG_ne0 rfl
        have hm₀_nonpos : meanPayoff E.u ψ₀ ≤ 0 := by
          dsimp only [meanPayoff, ψ₀]
          rw [h_cond_int Θ₀ hG₀ E.u]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hG₀_real_pos).le (hΘ₁_ic hΘ₁_ne)
        have h_ne : ψ₀ ≠ ψ₁ := fun h => by rw [h] at hm₀_nonpos; linarith
        simp only [g_val, indicator_of_mem (mem_singleton ψ₁),
          indicator_of_notMem (fun h => h_ne (mem_singleton_iff.mp h)), mul_zero, add_zero]
        change E.G.real Θ₁ * (meanPayoff E.u ψ₁ * acceptProb E ψ₁) = E.J Θ₁
        rw [← mul_assoc, h_u_term, h_acc_eq]
        rfl
    refine ⟨{ψ₁}, subset_rfl, ⟨⟨hτ_isTest, measurableSet_singleton ψ₁, hτ_trust⟩, fun τ' P' hτ'P' => ?_⟩, h_val_eq⟩
    rw [h_val_eq]
    exact h_opt_bound τ' P' hτ'P'
  · have hJ_le0 : E.J Θ₁ ≤ 0 := by
      rw [not_and_or] at h_pos
      rcases h_pos with hu_le0 | hG_le0
      · push Not at hu_le0
        dsimp only [Env.J]
        exact mul_nonpos_of_nonpos_of_nonneg hu_le0 measureReal_nonneg
      · have hG0 : E.G Θ₁ = 0 := le_antisymm (not_lt.mp hG_le0) bot_le
        have hu0 : ∫ θ in Θ₁, E.u θ ∂E.G = 0 := by
          rw [Measure.restrict_eq_zero.mpr hG0, integral_zero_measure]
        simp [Env.J, hu0]
    have hJ_eq0 : E.J Θ₁ = 0 := le_antisymm hJ_le0 hJ_nn
    have h_trust_empty : E.IsTrustworthy τ ∅ := by
      intro ψ _ ψt _
      simp [deviation, onPath]
    have h_val_empty : E.value τ ∅ = 0 := by
      simp [Env.value, valueWith, onPath]
    refine ⟨∅, empty_subset _, ⟨⟨hτ_isTest, MeasurableSet.empty, h_trust_empty⟩, fun τ' P' hτ'P' => ?_⟩, ?_⟩
    · rw [h_val_empty, ← hJ_eq0]
      exact h_opt_bound τ' P' hτ'P'
    · rw [h_val_empty, hJ_eq0]

theorem solution (E : Env) (hE : E.Standing) :
    (∃ Θ₁, E.SolvesPStar Θ₁) ∧
      ∀ Θ₁, E.SolvesPStar Θ₁ → ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
        E.IsOptimalOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ :=
  ⟨exists_PStar_sol E hE, fun _ hΘ₁ => detTest_isTest_and_optimal E hE hΘ₁⟩
