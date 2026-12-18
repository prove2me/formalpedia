-- Prove2me | solution 2 for UnanimousConsent.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T08:33:56.394475+00:00
-- url     : https://prove2.me/submissions/944449e3-000d-430c-8ee3-fe8fe74ce095

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2

open MeasureTheory Set Filter Topology
open scoped ENNReal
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

private lemma neyman_pearson_bang_bang_struct (E : Env) (hE : E.Standing)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C)
    {ω₀ : ℝ → ℝ} (hω₀ : IsProposalRule ω₀) (hω₀_v : 0 ≤ ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ stateSpace ∧
      0 ≤ ∫ θ in A, v θ ∂E.G ∧
      ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in A, E.u θ ∂E.G ∧
      (A = {θ ∈ stateSpace | 0 ≤ E.u θ} ∨
        (E.G {θ ∈ stateSpace | 0 < v θ} = 0 ∧
          A = {θ ∈ stateSpace | v θ = 0 ∧ 0 ≤ E.u θ}) ∨
        ∃ ηs : ℝ, 0 ≤ ηs ∧
          {θ ∈ stateSpace | 0 < E.u θ + ηs * v θ} ⊆ A ∧
          A ⊆ {θ ∈ stateSpace | 0 ≤ E.u θ + ηs * v θ} ∧
          ∫ θ in A, v θ ∂E.G = 0) := by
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
  · refine ⟨S 0, hS_meas 0, fun _ h => h.1, hf0, ?_, Or.inl (by ext θ; simp [S, u])⟩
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
      refine ⟨A, hA_meas, hA_sub, hAv, ?_, Or.inr (Or.inl ⟨hGP, rfl⟩)⟩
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
      refine ⟨A, hA_meas, hA_sub, hAv.ge, ?_, Or.inr (Or.inr ⟨ηs, hηs_nn, hA_lo,
        (fun θ hθ => by
          rcases hA_hi hθ with h1 | h2
          · exact ⟨h1.1, h1.2.le⟩
          · exact ⟨h2.1, (show E.u θ + ηs * v θ = 0 from h2.2).ge⟩), hAv⟩)⟩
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

private lemma neyman_pearson_bang_bang (E : Env) (hE : E.Standing)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C)
    {ω₀ : ℝ → ℝ} (hω₀ : IsProposalRule ω₀) (hω₀_v : 0 ≤ ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ stateSpace ∧
      0 ≤ ∫ θ in A, v θ ∂E.G ∧
      ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in A, E.u θ ∂E.G := by
  obtain ⟨A, hA1, hA2, hA3, hA4, _⟩ := neyman_pearson_bang_bang_struct E hE hv_meas hv_bdd hω₀ hω₀_v
  exact ⟨A, hA1, hA2, hA3, hA4⟩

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

/-! ### Theorem 4: Interval and Tail Optimal Tests under Negative Alignment -/

private lemma setIntegral_congr_symmDiff_null (E : Env) (hE : E.Standing)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAs : A ⊆ stateSpace) (hBs : B ⊆ stateSpace)
    (h_null : E.G (symmDiff A B) = 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    ∫ θ in A, f θ ∂E.G = ∫ θ in B, f θ ∂E.G := by
  have := hE.G_prob
  have hf_int : IntegrableOn f stateSpace E.G := integrableOn_stateSpace_of_bounded hf_meas hf_bdd
  rw [← inter_eq_self_of_subset_right hAs, ← setIntegral_indicator hA,
    ← inter_eq_self_of_subset_right hBs, ← setIntegral_indicator hB]
  refine setIntegral_congr_ae measurableSet_stateSpace ?_
  have h_ae : ∀ᵐ θ ∂E.G, θ ∉ symmDiff A B := ae_iff.mpr (by simpa using h_null)
  filter_upwards [h_ae] with θ hθ _
  by_cases h1 : θ ∈ A <;> by_cases h2 : θ ∈ B
  · simp [h1, h2]
  · exfalso; exact hθ (Or.inl ⟨h1, h2⟩)
  · exfalso; exact hθ (Or.inr ⟨h2, h1⟩)
  · simp [h1, h2]

private lemma tendsto_setIntegral_intervalSet (E : Env) (hE : E.Standing)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ stateSpace, |f θ| ≤ C)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => ∫ θ in intervalSet (a n) (b n), f θ ∂E.G) atTop
      (𝓝 (∫ θ in intervalSet a₀ b₀, f θ ∂E.G)) := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hf_bdd
  have h_int_rewrite : ∀ x y : ℝ,
      ∫ θ in intervalSet x y, f θ ∂E.G = ∫ θ in stateSpace, (Icc x y).indicator f θ ∂E.G := by
    intro x y
    have hI : MeasurableSet (intervalSet x y) := measurableSet_stateSpace.inter measurableSet_Icc
    have h_sub_I : intervalSet x y ⊆ stateSpace := inter_subset_left
    have h_eq : ∫ θ in intervalSet x y, f θ ∂E.G =
        ∫ θ in stateSpace, (intervalSet x y).indicator f θ ∂E.G := by
      symm
      rw [setIntegral_indicator hI, inter_eq_self_of_subset_right h_sub_I]
    rw [h_eq]
    refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
    by_cases hxy : θ ∈ Icc x y
    · have hθ_int : θ ∈ intervalSet x y := ⟨hθ, hxy⟩
      simp [hθ_int, hxy]
    · have hθ_not : θ ∉ intervalSet x y := fun h => hxy h.2
      simp [hθ_not, hxy]
  simp_rw [h_int_rewrite]
  have h_bound_int : IntegrableOn (fun _ : ℝ => max C 0) stateSpace E.G :=
    integrableOn_stateSpace_of_bounded measurable_const ⟨max C 0, fun _ _ => by rw [abs_of_nonneg (le_max_right _ _)]⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => max C 0)
    (fun n => (hf_meas.indicator measurableSet_Icc).aestronglyMeasurable) h_bound_int ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_stateSpace] with θ hθ
    rw [Real.norm_eq_abs]
    by_cases h : θ ∈ Icc (a n) (b n)
    · rw [indicator_of_mem h]; exact (hC θ hθ).trans (le_max_left _ _)
    · rw [indicator_of_notMem h, abs_zero]; exact le_max_right _ _
  · have h_ae_ne : ∀ᵐ θ ∂E.G, θ ≠ a₀ ∧ θ ≠ b₀ := by
      have ha_ae : ∀ᵐ θ ∂E.G, θ ≠ a₀ := ae_iff.mpr (by simpa using null_singleton E hE a₀)
      have hb_ae : ∀ᵐ θ ∂E.G, θ ≠ b₀ := ae_iff.mpr (by simpa using null_singleton E hE b₀)
      exact ha_ae.and hb_ae
    filter_upwards [ae_restrict_of_ae h_ae_ne] with θ ⟨hne_a, hne_b⟩
    rcases lt_or_gt_of_ne hne_a with h_lt_a | h_gt_a
    · rw [indicator_of_notMem (fun h => h_lt_a.not_ge h.1)]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha.eventually (eventually_gt_nhds h_lt_a))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [indicator_of_notMem (fun h => (hN n hn).not_ge h.1)]
    · rcases lt_or_gt_of_ne hne_b with h_lt_b | h_gt_b
      · rw [indicator_of_mem (show θ ∈ Icc a₀ b₀ from ⟨h_gt_a.le, h_lt_b.le⟩)]
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ha.eventually (eventually_lt_nhds h_gt_a))
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_gt_nhds h_lt_b))
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
        rw [indicator_of_mem (show θ ∈ Icc (a n) (b n) from ⟨(hN₁ n (le_trans (le_max_left _ _) hn)).le,
          (hN₂ n (le_trans (le_max_right _ _) hn)).le⟩)]
      · rw [indicator_of_notMem (fun h => h_gt_b.not_ge h.2)]
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_lt_nhds h_gt_b))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        rw [indicator_of_notMem (fun h => (hN n hn).not_ge h.2)]

private lemma tendsto_setIntegral_tailSet (E : Env) (hE : E.Standing)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ stateSpace, |f θ| ≤ C)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => ∫ θ in tailSet (a n) (b n), f θ ∂E.G) atTop
      (𝓝 (∫ θ in tailSet a₀ b₀, f θ ∂E.G)) := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hf_bdd
  have h_int_rewrite : ∀ x y : ℝ,
      ∫ θ in tailSet x y, f θ ∂E.G = ∫ θ in stateSpace, (Iic x ∪ Ici y).indicator f θ ∂E.G := by
    intro x y
    have hT : MeasurableSet (tailSet x y) :=
      measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)
    have h_sub_T : tailSet x y ⊆ stateSpace := inter_subset_left
    have h_eq : ∫ θ in tailSet x y, f θ ∂E.G =
        ∫ θ in stateSpace, (tailSet x y).indicator f θ ∂E.G := by
      symm
      rw [setIntegral_indicator hT, inter_eq_self_of_subset_right h_sub_T]
    rw [h_eq]
    refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
    by_cases hxy : θ ∈ Iic x ∪ Ici y
    · have hθ_t : θ ∈ tailSet x y := ⟨hθ, hxy⟩
      simp [hθ_t, hxy]
    · have hθ_not : θ ∉ tailSet x y := fun h => hxy h.2
      simp [hθ_not, hxy]
  simp_rw [h_int_rewrite]
  have h_bound_int : IntegrableOn (fun _ : ℝ => max C 0) stateSpace E.G :=
    integrableOn_stateSpace_of_bounded measurable_const ⟨max C 0, fun _ _ => by rw [abs_of_nonneg (le_max_right _ _)]⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => max C 0)
    (fun n => (hf_meas.indicator (measurableSet_Iic.union measurableSet_Ici)).aestronglyMeasurable) h_bound_int ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_stateSpace] with θ hθ
    rw [Real.norm_eq_abs]
    by_cases h : θ ∈ Iic (a n) ∪ Ici (b n)
    · rw [indicator_of_mem h]; exact (hC θ hθ).trans (le_max_left _ _)
    · rw [indicator_of_notMem h, abs_zero]; exact le_max_right _ _
  · have h_ae_ne : ∀ᵐ θ ∂E.G, θ ≠ a₀ ∧ θ ≠ b₀ := by
      have ha_ae : ∀ᵐ θ ∂E.G, θ ≠ a₀ := ae_iff.mpr (by simpa using null_singleton E hE a₀)
      have hb_ae : ∀ᵐ θ ∂E.G, θ ≠ b₀ := ae_iff.mpr (by simpa using null_singleton E hE b₀)
      exact ha_ae.and hb_ae
    filter_upwards [ae_restrict_of_ae h_ae_ne] with θ ⟨hne_a, hne_b⟩
    rcases lt_or_gt_of_ne hne_a with h_lt_a | h_gt_a
    · rw [indicator_of_mem (show θ ∈ Iic a₀ ∪ Ici b₀ from Or.inl h_lt_a.le)]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha.eventually (eventually_gt_nhds h_lt_a))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [indicator_of_mem (show θ ∈ Iic (a n) ∪ Ici (b n) from Or.inl (hN n hn).le)]
    · rcases lt_or_gt_of_ne hne_b with h_lt_b | h_gt_b
      · rw [indicator_of_notMem (by rintro (h | h); exact h_gt_a.not_ge h; exact h_lt_b.not_ge h)]
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ha.eventually (eventually_lt_nhds h_gt_a))
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_gt_nhds h_lt_b))
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
        rw [indicator_of_notMem (by
          rintro (h | h)
          · exact (hN₁ n (le_trans (le_max_left _ _) hn)).not_ge h
          · exact (hN₂ n (le_trans (le_max_right _ _) hn)).not_ge h)]
      · rw [indicator_of_mem (show θ ∈ Iic a₀ ∪ Ici b₀ from Or.inr h_gt_b.le)]
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_lt_nhds h_gt_b))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        rw [indicator_of_mem (show θ ∈ Iic (a n) ∪ Ici (b n) from Or.inr (hN n hn).le)]

private lemma continuous_setIntegral_tailSet_right (E : Env) (hE : E.Standing) (c : ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    Continuous (fun t => ∫ θ in tailSet c t, f θ ∂E.G) :=
  continuous_iff_seqContinuous.mpr fun _ _ ht =>
    tendsto_setIntegral_tailSet E hE hf_meas hf_bdd tendsto_const_nhds ht

private lemma continuous_setIntegral_tailSet_left (E : Env) (hE : E.Standing) (d : ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    Continuous (fun t => ∫ θ in tailSet t d, f θ ∂E.G) :=
  continuous_iff_seqContinuous.mpr fun _ _ ht =>
    tendsto_setIntegral_tailSet E hE hf_meas hf_bdd ht tendsto_const_nhds

private lemma concave_zeros_finite {w : ℝ → ℝ}
    (hw : ConcaveOn ℝ stateSpace w) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ stateSpace) (hw₀ : 0 < w θ₀) :
    {θ ∈ stateSpace | w θ = 0}.Finite := by
  let E0 : Set ℝ := {θ ∈ stateSpace | w θ = 0}
  have h_left : (E0 ∩ Iio θ₀).encard ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun x y hx hy => ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · let a : ℝ := (θ₀ - y) / (θ₀ - x)
      let b : ℝ := (y - x) / (θ₀ - x)
      have ha : 0 < a := div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)
      have hb : 0 < b := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hx.2)
      have hne' : θ₀ - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hne']; ring
      have hcomb : a * x + b * θ₀ = y := by dsimp [a, b]; field_simp [hne']; ring
      have hineq := hw.2 hx.1.1 hθ₀ ha.le hb.le hab
      simp only [smul_eq_mul, hcomb] at hineq
      have hwx : w x = 0 := hx.1.2
      have hwy : w y = 0 := hy.1.2
      rw [hwx, hwy, mul_zero, zero_add] at hineq
      linarith [mul_pos hb hw₀]
    · let a : ℝ := (θ₀ - x) / (θ₀ - y)
      let b : ℝ := (x - y) / (θ₀ - y)
      have ha : 0 < a := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
      have hb : 0 < b := div_pos (sub_pos.mpr hyx) (sub_pos.mpr hy.2)
      have hne' : θ₀ - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy.2)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hne']; ring
      have hcomb : a * y + b * θ₀ = x := by dsimp [a, b]; field_simp [hne']; ring
      have hineq := hw.2 hy.1.1 hθ₀ ha.le hb.le hab
      simp only [smul_eq_mul, hcomb] at hineq
      have hwx : w x = 0 := hx.1.2
      have hwy : w y = 0 := hy.1.2
      rw [hwy, hwx, mul_zero, zero_add] at hineq
      linarith [mul_pos hb hw₀]
  have h_right : (E0 ∩ Ioi θ₀).encard ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun x y hx hy => ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · let a : ℝ := (y - x) / (y - θ₀)
      let b : ℝ := (x - θ₀) / (y - θ₀)
      have ha : 0 < a := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hy.2)
      have hb : 0 < b := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
      have hne' : y - θ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy.2)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hne']; ring
      have hcomb : a * θ₀ + b * y = x := by dsimp [a, b]; field_simp [hne']; ring
      have hineq := hw.2 hθ₀ hy.1.1 ha.le hb.le hab
      simp only [smul_eq_mul, hcomb] at hineq
      have hwx : w x = 0 := hx.1.2
      have hwy : w y = 0 := hy.1.2
      rw [hwy, hwx, mul_zero, add_zero] at hineq
      linarith [mul_pos ha hw₀]
    · let a : ℝ := (x - y) / (x - θ₀)
      let b : ℝ := (y - θ₀) / (x - θ₀)
      have ha : 0 < a := div_pos (sub_pos.mpr hyx) (sub_pos.mpr hx.2)
      have hb : 0 < b := div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)
      have hne' : x - θ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hne']; ring
      have hcomb : a * θ₀ + b * x = y := by dsimp [a, b]; field_simp [hne']; ring
      have hineq := hw.2 hθ₀ hx.1.1 ha.le hb.le hab
      simp only [smul_eq_mul, hcomb] at hineq
      have hwx : w x = 0 := hx.1.2
      have hwy : w y = 0 := hy.1.2
      rw [hwx, hwy, mul_zero, add_zero] at hineq
      linarith [mul_pos ha hw₀]
  have hL_fin : (E0 ∩ Iio θ₀).Finite :=
    Set.encard_lt_top_iff.mp (h_left.trans_lt (WithTop.coe_lt_top 1))
  have hR_fin : (E0 ∩ Ioi θ₀).Finite :=
    Set.encard_lt_top_iff.mp (h_right.trans_lt (WithTop.coe_lt_top 1))
  have h_sub : E0 ⊆ (E0 ∩ Iio θ₀) ∪ (E0 ∩ Ioi θ₀) := by
    intro θ hθ
    rcases lt_trichotomy θ θ₀ with h1 | rfl | h2
    · exact Or.inl ⟨hθ, h1⟩
    · exfalso; linarith [hθ.2]
    · exact Or.inr ⟨hθ, h2⟩
  exact (hL_fin.union hR_fin).subset h_sub

private lemma convex_subset_stateSpace_symmDiff_null (E : Env) (hE : E.Standing)
    {K : Set ℝ} (hK_sub : K ⊆ stateSpace) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) :
    sInf K ∈ stateSpace ∧ sSup K ∈ stateSpace ∧ sInf K ≤ sSup K ∧
      E.G (symmDiff K (intervalSet (sInf K) (sSup K))) = 0 := by
  have h_bdd_below : BddBelow K := ⟨-1, fun _ hx => (hK_sub hx).1⟩
  have h_bdd_above : BddAbove K := ⟨1, fun _ hx => (hK_sub hx).2⟩
  let a := sInf K
  let b := sSup K
  have ha_mem : a ∈ stateSpace := by
    refine ⟨le_csInf hK_ne fun _ hx => (hK_sub hx).1, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (csInf_le h_bdd_below hx₀).trans (hK_sub hx₀).2
  have hb_mem : b ∈ stateSpace := by
    refine ⟨?_, csSup_le hK_ne fun _ hx => (hK_sub hx).2⟩
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (hK_sub hx₀).1.trans (le_csSup h_bdd_above hx₀)
  have hab : a ≤ b := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (csInf_le h_bdd_below hx₀).trans (le_csSup h_bdd_above hx₀)
  have h_sub_pair : symmDiff K (intervalSet a b) ⊆ ({a, b} : Set ℝ) := by
    rintro θ (⟨hθK, hθI⟩ | ⟨hθI, hθK⟩)
    · exfalso
      exact hθI ⟨hK_sub hθK, csInf_le h_bdd_below hθK, le_csSup h_bdd_above hθK⟩
    · by_contra h_not
      have hne_a : θ ≠ a := fun h => h_not (Or.inl h)
      have hne_b : θ ≠ b := fun h => h_not (Or.inr h)
      have h_lt_a : a < θ := lt_of_le_of_ne hθI.2.1 hne_a.symm
      have h_lt_b : θ < b := lt_of_le_of_ne hθI.2.2 hne_b
      obtain ⟨x, hxK, hx_lt⟩ := exists_lt_of_csInf_lt hK_ne h_lt_a
      obtain ⟨y, hyK, hy_gt⟩ := exists_lt_of_lt_csSup hK_ne h_lt_b
      exact hθK (hK_conv.ordConnected.out hxK hyK ⟨hx_lt.le, hy_gt.le⟩)
  have h_pair_null : E.G ({a, b} : Set ℝ) = 0 := by
    have h_le : E.G ({a, b} : Set ℝ) ≤ E.G {a} + E.G {b} := by
      rw [show ({a, b} : Set ℝ) = {a} ∪ {b} from rfl]
      exact measure_union_le _ _
    rw [null_singleton E hE a, null_singleton E hE b, add_zero] at h_le
    exact le_antisymm h_le bot_le
  exact ⟨ha_mem, hb_mem, hab, measure_mono_null h_sub_pair h_pair_null⟩

private lemma acc_min_or_antitone_cofinal {acc : Set ℝ} (hacc_ne : acc.Nonempty) :
    (∃ l₀ ∈ acc, ∀ l ∈ acc, l₀ ≤ l) ∨
    (∃ lseq : ℕ → ℝ, (∀ n, lseq n ∈ acc) ∧ Antitone lseq ∧ ∀ l ∈ acc, ∃ n, lseq n ≤ l) := by
  by_cases h_min : ∃ l₀ ∈ acc, ∀ l ∈ acc, l₀ ≤ l
  · exact Or.inl h_min
  · right
    push Not at h_min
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
      induction n with
      | zero => exact hyn_l.le
      | succ k _ => exact (min_le_right _ _).trans hyn_l.le
    exact ⟨lseq, hlseq_acc, hlseq_anti, hlseq_cofinal⟩

private lemma concave_dominates_single (E : Env) (hE : E.Standing) (hu : E.UIsState)
    (hneg : E.NegativelyAligned) {l₀ : ℝ} (hl₀ : l₀ ∈ E.Λ)
    (hconc : ConcaveOn ℝ stateSpace (fun θ => E.v θ l₀))
    {ω₀ : ℝ → ℝ} (hω₀ : IsProposalRule ω₀)
    (hω₀_u : 0 < ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G)
    (hω₀_v : 0 ≤ ∫ θ in stateSpace, E.v θ l₀ * ω₀ θ ∂E.G) :
    ∃ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a < b ∧
      ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in intervalSet a b, E.u θ ∂E.G ∧
      0 ≤ ∫ θ in intervalSet a b, E.v θ l₀ ∂E.G := by
  have := hE.G_prob
  have : NullSingletonClass E.G := noAtoms_of_absCont_volume hE.G_density
  obtain ⟨C_v, hCv⟩ := hE.v_bdd
  let v : ℝ → ℝ := fun θ => E.v θ l₀
  have hv_meas : Measurable v := hE.v_meas.comp (measurable_id.prodMk measurable_const)
  have hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C := ⟨C_v, fun θ hθ => hCv θ hθ l₀ hl₀⟩
  obtain ⟨A, hA_meas, hA_sub, hA_v, hA_u, h_cases⟩ :=
    neyman_pearson_bang_bang_struct E hE hv_meas hv_bdd hω₀ hω₀_v
  have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
  have hv_int : IntegrableOn v stateSpace E.G := integrableOn_stateSpace_of_bounded hv_meas hv_bdd
  have hA_u_pos : 0 < ∫ θ in A, E.u θ ∂E.G := hω₀_u.trans_le hA_u
  have h_shift_left : ∀ a b : ℝ, a ∈ stateSpace → b ∈ stateSpace → a ≤ b →
      0 < ∫ θ in intervalSet a b, E.u θ ∂E.G → 0 ≤ ∫ θ in intervalSet a b, v θ ∂E.G →
      (E.G {θ ∈ stateSpace | 0 < v θ} = 0 ∨ ∫ θ in intervalSet a b, v θ ∂E.G = 0) →
      ∃ a' ∈ Icc (-1 : ℝ) 0, ∃ b' ∈ Icc (0 : ℝ) 1, a' < b' ∧
        ∫ θ in intervalSet a b, E.u θ ∂E.G ≤ ∫ θ in intervalSet a' b', E.u θ ∂E.G ∧
        0 ≤ ∫ θ in intervalSet a' b', v θ ∂E.G := by
    intro a b ha_ss hb_ss hab hu_pos hv_nn h_aux
    have hb_pos : 0 < b := by
      by_contra hb_le
      push Not at hb_le
      have h_nonpos : ∫ θ in intervalSet a b, E.u θ ∂E.G ≤ 0 := by
        refine setIntegral_nonpos (measurableSet_stateSpace.inter measurableSet_Icc) fun θ hθ => ?_
        rw [hu θ hθ.1]
        exact hθ.2.2.trans hb_le
      exact hu_pos.not_ge h_nonpos
    by_cases ha_le0 : a ≤ 0
    · exact ⟨a, ⟨ha_ss.1, ha_le0⟩, b, ⟨hb_pos.le, hb_ss.2⟩, lt_of_le_of_lt ha_le0 hb_pos, le_rfl, hv_nn⟩
    · push Not at ha_le0
      let L : Set ℝ := stateSpace ∩ Ico 0 a
      have hL_meas : MeasurableSet L := measurableSet_stateSpace.inter measurableSet_Ico
      have hL_sub : L ⊆ stateSpace := inter_subset_left
      have h_split_u : intervalSet 0 b = L ∪ intervalSet a b := by
        ext θ
        simp only [intervalSet, L, stateSpace, mem_inter_iff, mem_Icc, mem_Ico, mem_union]
        constructor
        · rintro ⟨hθ, h0, hθb⟩
          by_cases hθa : θ < a
          · exact Or.inl ⟨hθ, h0, hθa⟩
          · exact Or.inr ⟨hθ, not_lt.mp hθa, hθb⟩
        · rintro (⟨hθ, h0, hθa⟩ | ⟨hθ, hθa, hθb⟩)
          · exact ⟨hθ, h0, hθa.le.trans hab⟩
          · exact ⟨hθ, ha_le0.le.trans hθa, hθb⟩
      have h_disj : Disjoint L (intervalSet a b) := by
        rw [disjoint_left]
        intro θ h1 h2
        exact h1.2.2.not_ge h2.2.1
      have hL_u_nn : 0 ≤ ∫ θ in L, E.u θ ∂E.G := by
        refine setIntegral_nonneg hL_meas fun θ hθ => ?_
        rw [hu θ hθ.1]
        exact hθ.2.1
      have hu_I0b : ∫ θ in intervalSet 0 b, E.u θ ∂E.G =
          ∫ θ in L, E.u θ ∂E.G + ∫ θ in intervalSet a b, E.u θ ∂E.G := by
        rw [h_split_u, setIntegral_union h_disj (measurableSet_stateSpace.inter measurableSet_Icc)
          (hu_int.mono_set hL_sub) (hu_int.mono_set inter_subset_left)]
      have hv_I0b : ∫ θ in intervalSet 0 b, v θ ∂E.G =
          ∫ θ in L, v θ ∂E.G + ∫ θ in intervalSet a b, v θ ∂E.G := by
        rw [h_split_u, setIntegral_union h_disj (measurableSet_stateSpace.inter measurableSet_Icc)
          (hv_int.mono_set hL_sub) (hv_int.mono_set inter_subset_left)]
      have h_va_nn : 0 ≤ v a := by
        rcases h_aux with hGP | hv0
        · have h_I_ne0 : E.G (intervalSet a b) ≠ 0 := by
            intro h0
            have : ∫ θ in intervalSet a b, E.u θ ∂E.G = 0 := by
              rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
            linarith
          have h_pos_pos : 0 < E.G (intervalSet a b) := pos_iff_ne_zero.mpr h_I_ne0
          have h_sub_I : ∀ θ ∈ intervalSet a b, v θ ≤ v a := fun θ hθ =>
            hneg l₀ hl₀ ha_ss hθ.1 hθ.2.1
          by_contra hva_neg
          push Not at hva_neg
          have h_real_pos : 0 < E.G.real (intervalSet a b) :=
            ENNReal.toReal_pos h_I_ne0 (measure_ne_top E.G _)
          have h_int_lt : ∫ θ in intervalSet a b, v θ ∂E.G ≤
              E.G.real (intervalSet a b) * v a := by
            have h1 : ∫ θ in intervalSet a b, v θ ∂E.G ≤ ∫ _ in intervalSet a b, v a ∂E.G :=
              setIntegral_mono_on (hv_int.mono_set inter_subset_left)
                (integrableOn_const (measure_ne_top E.G _))
                (measurableSet_stateSpace.inter measurableSet_Icc) h_sub_I
            simpa [setIntegral_const, smul_eq_mul] using h1
          have h_neg : E.G.real (intervalSet a b) * v a < 0 := mul_neg_of_pos_of_neg h_real_pos hva_neg
          linarith
        · have h_I_ne0 : E.G (intervalSet a b) ≠ 0 := by
            intro h0
            have : ∫ θ in intervalSet a b, E.u θ ∂E.G = 0 := by
              rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
            linarith
          by_contra hva_neg
          push Not at hva_neg
          have h_real_pos : 0 < E.G.real (intervalSet a b) :=
            ENNReal.toReal_pos h_I_ne0 (measure_ne_top E.G _)
          have h_int_lt : ∫ θ in intervalSet a b, v θ ∂E.G ≤
              E.G.real (intervalSet a b) * v a := by
            have h1 : ∫ θ in intervalSet a b, v θ ∂E.G ≤ ∫ _ in intervalSet a b, v a ∂E.G :=
              setIntegral_mono_on (hv_int.mono_set inter_subset_left)
                (integrableOn_const (measure_ne_top E.G _))
                (measurableSet_stateSpace.inter measurableSet_Icc)
                fun θ hθ => hneg l₀ hl₀ ha_ss hθ.1 hθ.2.1
            simpa [setIntegral_const, smul_eq_mul] using h1
          have h_neg : E.G.real (intervalSet a b) * v a < 0 := mul_neg_of_pos_of_neg h_real_pos hva_neg
          linarith
      have hL_v_nn : 0 ≤ ∫ θ in L, v θ ∂E.G := by
        refine setIntegral_nonneg hL_meas fun θ hθ => ?_
        exact h_va_nn.trans (hneg l₀ hl₀ hθ.1 ha_ss hθ.2.2.le)
      refine ⟨0, ⟨by norm_num, le_rfl⟩, b, ⟨hb_pos.le, hb_ss.2⟩, hb_pos, ?_, ?_⟩
      · linarith
      · linarith
  rcases h_cases with rfl | ⟨hGP, rfl⟩ | ⟨ηs, hηs_nn, hA_lo, hA_hi, hAv⟩
  · have h_eq_I : ({θ ∈ stateSpace | 0 ≤ E.u θ} : Set ℝ) = intervalSet 0 1 := by
      ext θ
      simp only [mem_ofPred_eq, intervalSet, stateSpace, mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨hθ, hu_nn⟩
        rw [hu θ hθ] at hu_nn
        exact ⟨hθ, hu_nn, hθ.2⟩
      · rintro ⟨hθ, h0, _⟩
        exact ⟨hθ, by rw [hu θ hθ]; exact h0⟩
    rw [h_eq_I] at hA_v hA_u
    exact ⟨0, 1, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, by norm_num, hA_u, hA_v⟩
  · let A₀ : Set ℝ := {θ ∈ stateSpace | v θ = 0 ∧ 0 ≤ E.u θ}
    have hA₀_sub : A₀ ⊆ stateSpace := fun _ h => h.1
    have hA₀_conv : Convex ℝ A₀ := by
      intro x hx y hy c d hc hd hcd
      have hx_ss : x ∈ stateSpace := hx.1
      have hy_ss : y ∈ stateSpace := hy.1
      have hz_ss : c * x + d * y ∈ stateSpace := (convex_Icc (-1 : ℝ) 1) hx_ss hy_ss hc hd hcd
      refine ⟨hz_ss, ?_, ?_⟩
      · have hz_v : v (c * x + d * y) = 0 := by
          dsimp only [v]
          rcases le_total x y with hxy | hyx
          · have hx1 : c * x + d * x = x := by rw [← add_mul, hcd, one_mul]
            have hy1 : c * y + d * y = y := by rw [← add_mul, hcd, one_mul]
            have h1 : x ≤ c * x + d * y := by linarith [mul_le_mul_of_nonneg_left hxy hd]
            have h2 : c * x + d * y ≤ y := by linarith [mul_le_mul_of_nonneg_left hxy hc]
            have hv1 := hneg l₀ hl₀ hz_ss hy_ss h2
            have hv2 := hneg l₀ hl₀ hx_ss hz_ss h1
            dsimp only at hv1 hv2
            rw [show E.v y l₀ = 0 from hy.2.1] at hv1
            rw [show E.v x l₀ = 0 from hx.2.1] at hv2
            exact le_antisymm hv2 hv1
          · have hy1 : c * y + d * y = y := by rw [← add_mul, hcd, one_mul]
            have hx1 : c * x + d * x = x := by rw [← add_mul, hcd, one_mul]
            have h1 : y ≤ c * x + d * y := by linarith [mul_le_mul_of_nonneg_left hyx hc]
            have h2 : c * x + d * y ≤ x := by linarith [mul_le_mul_of_nonneg_left hyx hd]
            have hv1 := hneg l₀ hl₀ hz_ss hx_ss h2
            have hv2 := hneg l₀ hl₀ hy_ss hz_ss h1
            dsimp only at hv1 hv2
            rw [show E.v x l₀ = 0 from hx.2.1] at hv1
            rw [show E.v y l₀ = 0 from hy.2.1] at hv2
            exact le_antisymm hv2 hv1
        exact hz_v
      · simp only [smul_eq_mul]
        rw [hu _ hz_ss]
        have hx_u : 0 ≤ x := by rw [← hu x hx_ss]; exact hx.2.2
        have hy_u : 0 ≤ y := by rw [← hu y hy_ss]; exact hy.2.2
        nlinarith
    have hA₀_ne : A₀.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have : ∫ θ in A₀, E.u θ ∂E.G = 0 := by simp [h_empty]
      linarith
    obtain ⟨ha_ss, hb_ss, hab, h_sd_null⟩ := convex_subset_stateSpace_symmDiff_null E hE hA₀_sub hA₀_conv hA₀_ne
    have hI_meas : MeasurableSet (intervalSet (sInf A₀) (sSup A₀)) :=
      measurableSet_stateSpace.inter measurableSet_Icc
    have h_u_eq := setIntegral_congr_symmDiff_null E hE hA_meas hI_meas hA₀_sub inter_subset_left h_sd_null hE.u_meas hE.u_bdd
    have h_v_eq := setIntegral_congr_symmDiff_null E hE hA_meas hI_meas hA₀_sub inter_subset_left h_sd_null hv_meas hv_bdd
    obtain ⟨a', ha', b', hb', hab', hu', hv'⟩ :=
      h_shift_left (sInf A₀) (sSup A₀) ha_ss hb_ss hab (h_u_eq ▸ hA_u_pos) (h_v_eq ▸ hA_v) (Or.inl hGP)
    exact ⟨a', b', ha', hb', hab', hA_u.trans (h_u_eq.symm ▸ hu'), hv'⟩
  · let w : ℝ → ℝ := fun θ => θ + ηs * v θ
    have hw_conc : ConcaveOn ℝ stateSpace w := by
      refine ⟨convex_Icc (-1) 1, fun x hx y hy c d hc hd hcd => ?_⟩
      have hv_ineq := hconc.2 hx hy hc hd hcd
      simp only [smul_eq_mul, w] at hv_ineq ⊢
      linarith [mul_le_mul_of_nonneg_left hv_ineq hηs_nn]
    have hw_eq : ∀ θ ∈ stateSpace, E.u θ + ηs * v θ = w θ := fun θ hθ => by simp [w, hu θ hθ]
    let S_strict : Set ℝ := {θ ∈ stateSpace | 0 < w θ}
    let E0 : Set ℝ := {θ ∈ stateSpace | w θ = 0}
    have hSs_sub : S_strict ⊆ stateSpace := fun _ h => h.1
    have hSs_ne : S_strict.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hw_le0 : ∀ θ ∈ stateSpace, w θ ≤ 0 := fun θ hθ => by
        by_contra h_gt; push Not at h_gt
        have : θ ∈ S_strict := ⟨hθ, h_gt⟩
        rw [h_empty] at this; exact this
      have h_int_nonpos : ∫ θ in stateSpace, (E.u θ + ηs * v θ) * ω₀ θ ∂E.G ≤ 0 := by
        refine setIntegral_nonpos measurableSet_stateSpace fun θ hθ => ?_
        rw [hw_eq θ hθ]
        exact mul_nonpos_of_nonpos_of_nonneg (hw_le0 θ hθ) (hω₀.2 θ).1
      have hω₀_int_u : IntegrableOn (fun θ => E.u θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hE.u_bdd
        refine integrableOn_stateSpace_of_bounded (hE.u_meas.mul hω₀.1) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
        calc |E.u θ| * ω₀ θ ≤ |E.u θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
          _ = |E.u θ| := mul_one _
          _ ≤ C := hC θ hθ
          _ ≤ max C 0 := le_max_left _ _
      have hω₀_int_v : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀.1) ⟨max C_v 0, fun θ hθ => ?_⟩
        rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
        calc |v θ| * ω₀ θ ≤ |v θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
          _ = |v θ| := mul_one _
          _ ≤ C_v := hCv θ hθ l₀ hl₀
          _ ≤ max C_v 0 := le_max_left _ _
      have h_split : ∫ θ in stateSpace, (E.u θ + ηs * v θ) * ω₀ θ ∂E.G =
          ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G + ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := by
        have h_fn : (fun θ => (E.u θ + ηs * v θ) * ω₀ θ) =
            fun θ => E.u θ * ω₀ θ + ηs * (v θ * ω₀ θ) := by ext θ; ring
        rw [h_fn, integral_add hω₀_int_u (hω₀_int_v.const_mul ηs), integral_const_mul]
      linarith [mul_nonneg hηs_nn hω₀_v]
    obtain ⟨θ₀, hθ₀_mem⟩ := hSs_ne
    have hE0_fin : E0.Finite := concave_zeros_finite hw_conc hθ₀_mem.1 hθ₀_mem.2
    have hE0_null : E.G E0 = 0 := hE0_fin.measure_zero E.G
    have hSs_conv : Convex ℝ S_strict := by
      intro x hx y hy c d hc hd hcd
      refine ⟨(convex_Icc (-1 : ℝ) 1) hx.1 hy.1 hc hd hcd, ?_⟩
      have h_ineq := hw_conc.2 hx.1 hy.1 hc hd hcd
      simp only [smul_eq_mul] at h_ineq ⊢
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        subst hd1; simpa using hy.2
      · have h_pos : 0 < c * w x + d * w y :=
          add_pos_of_pos_of_nonneg (mul_pos hc_pos hx.2) (mul_nonneg hd hy.2.le)
        exact h_pos.trans_le h_ineq
    obtain ⟨ha_ss, hb_ss, hab, h_sd_Ss⟩ := convex_subset_stateSpace_symmDiff_null E hE hSs_sub hSs_conv ⟨θ₀, hθ₀_mem⟩
    have h_sd_A : E.G (symmDiff A (intervalSet (sInf S_strict) (sSup S_strict))) = 0 := by
      have h_sub : symmDiff A (intervalSet (sInf S_strict) (sSup S_strict)) ⊆
          E0 ∪ symmDiff S_strict (intervalSet (sInf S_strict) (sSup S_strict)) := by
        rintro θ (⟨hθA, hθI⟩ | ⟨hθI, hθA⟩)
        · by_cases hθE0 : θ ∈ E0
          · exact Or.inl hθE0
          · have h_le := hA_hi hθA
            simp only [mem_ofPred_eq] at h_le
            rw [hw_eq θ h_le.1] at h_le
            have h_pos : 0 < w θ := lt_of_le_of_ne h_le.2 (fun h => hθE0 ⟨h_le.1, h.symm⟩)
            exact Or.inr (Or.inl ⟨⟨h_le.1, h_pos⟩, hθI⟩)
        · refine Or.inr (Or.inr ⟨hθI, ?_⟩)
          intro hθSs
          apply hθA
          apply hA_lo
          exact ⟨hθSs.1, by rw [hw_eq θ hθSs.1]; exact hθSs.2⟩
      have h_le : E.G (symmDiff A (intervalSet (sInf S_strict) (sSup S_strict))) ≤
          E.G E0 + E.G (symmDiff S_strict (intervalSet (sInf S_strict) (sSup S_strict))) :=
        (measure_mono h_sub).trans (measure_union_le _ _)
      rw [hE0_null, h_sd_Ss, zero_add] at h_le
      exact le_antisymm h_le bot_le
    have hI_meas : MeasurableSet (intervalSet (sInf S_strict) (sSup S_strict)) :=
      measurableSet_stateSpace.inter measurableSet_Icc
    have h_u_eq := setIntegral_congr_symmDiff_null E hE hA_meas hI_meas hA_sub inter_subset_left h_sd_A hE.u_meas hE.u_bdd
    have h_v_eq := setIntegral_congr_symmDiff_null E hE hA_meas hI_meas hA_sub inter_subset_left h_sd_A hv_meas hv_bdd
    obtain ⟨a', ha', b', hb', hab', hu', hv'⟩ :=
      h_shift_left (sInf S_strict) (sSup S_strict) ha_ss hb_ss hab (h_u_eq ▸ hA_u_pos) (h_v_eq ▸ hAv.ge) (Or.inr (h_v_eq ▸ hAv))
    exact ⟨a', b', ha', hb', hab', hA_u.trans (h_u_eq.symm ▸ hu'), hv'⟩

private lemma convex_dominates_single (E : Env) (hE : E.Standing) (hu : E.UIsState)
    (hneg : E.NegativelyAligned) {l₀ : ℝ} (hl₀ : l₀ ∈ E.Λ)
    (hconv : ConvexOn ℝ stateSpace (fun θ => E.v θ l₀))
    {ω₀ : ℝ → ℝ} (hω₀ : IsProposalRule ω₀)
    (hω₀_u : 0 < ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G)
    (hω₀_v : 0 ≤ ∫ θ in stateSpace, E.v θ l₀ * ω₀ θ ∂E.G) :
    ∃ a b : ℝ, a ∈ Icc (-2 : ℝ) 1 ∧ b ∈ Icc (-2 : ℝ) 1 ∧ a ≤ b ∧
      ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in tailSet a b, E.u θ ∂E.G ∧
      0 ≤ ∫ θ in tailSet a b, E.v θ l₀ ∂E.G := by
  have := hE.G_prob
  have : NullSingletonClass E.G := noAtoms_of_absCont_volume hE.G_density
  obtain ⟨C_v, hCv⟩ := hE.v_bdd
  let v : ℝ → ℝ := fun θ => E.v θ l₀
  have hv_meas : Measurable v := hE.v_meas.comp (measurable_id.prodMk measurable_const)
  have hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C := ⟨C_v, fun θ hθ => hCv θ hθ l₀ hl₀⟩
  obtain ⟨A, hA_meas, hA_sub, hA_v, hA_u, h_cases⟩ :=
    neyman_pearson_bang_bang_struct E hE hv_meas hv_bdd hω₀ hω₀_v
  have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
  have hv_int : IntegrableOn v stateSpace E.G := integrableOn_stateSpace_of_bounded hv_meas hv_bdd
  rcases h_cases with rfl | ⟨hGP, rfl⟩ | ⟨ηs, hηs_nn, hA_lo, hA_hi, hAv⟩
  · have h_eq_T : ({θ ∈ stateSpace | 0 ≤ E.u θ} : Set ℝ) = tailSet (-2) 0 := by
      ext θ
      simp only [mem_ofPred_eq, tailSet, stateSpace, mem_inter_iff, mem_Icc, mem_union, mem_Iic, mem_Ici]
      constructor
      · rintro ⟨hθ, hu_nn⟩
        rw [hu θ hθ] at hu_nn
        exact ⟨hθ, Or.inr hu_nn⟩
      · rintro ⟨hθ, h1 | h2⟩
        · exfalso; linarith [hθ.1]
        · exact ⟨hθ, by rw [hu θ hθ]; exact h2⟩
    rw [h_eq_T] at hA_v hA_u
    exact ⟨-2, 0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, hA_u, hA_v⟩
  · exfalso
    obtain ⟨θ₁, hθ₁_ss, hθ₁_neg⟩ := hE.v_neg l₀ hl₀
    let Z : Set ℝ := {θ ∈ stateSpace | v θ = 0}
    have hZ_card : Z.encard ≤ 1 := by
      refine Set.encard_le_one_iff.mpr fun a b ha hb => ?_
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hb_lt : b < θ₁ := by
          by_contra h_ge
          push Not at h_ge
          linarith [hb.2, hneg l₀ hl₀ hθ₁_ss hb.1 h_ge, hθ₁_neg]
        let c : ℝ := (θ₁ - b) / (θ₁ - a)
        let d : ℝ := (b - a) / (θ₁ - a)
        have hne_ab : θ₁ - a ≠ 0 := sub_ne_zero.mpr (hab.trans hb_lt).ne'
        have hc : 0 < c := div_pos (sub_pos.mpr hb_lt) (sub_pos.mpr (hab.trans hb_lt))
        have hd : 0 < d := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hb_lt))
        have hcd : c + d = 1 := by dsimp [c, d]; field_simp [hne_ab]; ring
        have hcomb : c * a + d * θ₁ = b := by dsimp [c, d]; field_simp [hne_ab]; ring
        have hineq := hconv.2 ha.1 hθ₁_ss hc.le hd.le hcd
        simp only [smul_eq_mul, hcomb] at hineq
        have ha0 : E.v a l₀ = 0 := ha.2
        have hb0 : E.v b l₀ = 0 := hb.2
        rw [ha0, hb0] at hineq
        linarith [mul_neg_of_pos_of_neg hd hθ₁_neg]
      · have ha_lt : a < θ₁ := by
          by_contra h_ge
          push Not at h_ge
          linarith [ha.2, hneg l₀ hl₀ hθ₁_ss ha.1 h_ge, hθ₁_neg]
        let c : ℝ := (θ₁ - a) / (θ₁ - b)
        let d : ℝ := (a - b) / (θ₁ - b)
        have hne_ba : θ₁ - b ≠ 0 := sub_ne_zero.mpr (hba.trans ha_lt).ne'
        have hc : 0 < c := div_pos (sub_pos.mpr ha_lt) (sub_pos.mpr (hba.trans ha_lt))
        have hd : 0 < d := div_pos (sub_pos.mpr hba) (sub_pos.mpr (hba.trans ha_lt))
        have hcd : c + d = 1 := by dsimp [c, d]; field_simp [hne_ba]; ring
        have hcomb : c * b + d * θ₁ = a := by dsimp [c, d]; field_simp [hne_ba]; ring
        have hineq := hconv.2 hb.1 hθ₁_ss hc.le hd.le hcd
        simp only [smul_eq_mul, hcomb] at hineq
        have ha0 : E.v a l₀ = 0 := ha.2
        have hb0 : E.v b l₀ = 0 := hb.2
        rw [ha0, hb0] at hineq
        linarith [mul_neg_of_pos_of_neg hd hθ₁_neg]
    have hZ_null : E.G Z = 0 := (Set.encard_lt_top_iff.mp (hZ_card.trans_lt (WithTop.coe_lt_top 1))).measure_zero E.G
    have hv_ae_neg : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ < 0 := by
      have h_pos_null : E.G {θ ∈ stateSpace | 0 < v θ} = 0 := hGP
      have h_ae1 : ∀ᵐ θ ∂E.G, θ ∉ ({θ ∈ stateSpace | 0 < v θ} ∪ Z) := by
        have h_u0 : E.G ({θ ∈ stateSpace | 0 < v θ} ∪ Z) = 0 := by
          have h_le : E.G ({θ ∈ stateSpace | 0 < v θ} ∪ Z) ≤ E.G {θ ∈ stateSpace | 0 < v θ} + E.G Z :=
            measure_union_le _ _
          rw [h_pos_null, hZ_null, zero_add] at h_le
          exact le_antisymm h_le bot_le
        refine (ae_iff (μ := E.G)).mpr ?_
        convert h_u0 using 2
        ext θ
        simp only [mem_ofPred_eq, mem_union, not_not]
      filter_upwards [ae_restrict_mem measurableSet_stateSpace, ae_restrict_of_ae h_ae1] with θ hθ h_not
      by_contra h_ge
      push Not at h_ge
      rcases eq_or_lt_of_le h_ge with hv0 | hv_pos
      · exact h_not (Or.inr ⟨hθ, hv0.symm⟩)
      · exact h_not (Or.inl ⟨hθ, hv_pos⟩)
    have h_vω_neg_contr : False := by
      have hvω_nonpos : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ * ω₀ θ ≤ 0 := by
        filter_upwards [hv_ae_neg] with θ hθ
        exact mul_nonpos_of_nonpos_of_nonneg hθ.le (hω₀.2 θ).1
      have hvω_int : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀.1) ⟨max C_v 0, fun θ hθ => ?_⟩
        rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
        calc |v θ| * ω₀ θ ≤ |v θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
          _ = |v θ| := mul_one _
          _ ≤ C_v := hCv θ hθ l₀ hl₀
          _ ≤ max C_v 0 := le_max_left _ _
      have hvω_le0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G ≤ 0 := integral_nonpos_of_ae hvω_nonpos
      have hvω_eq0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G = 0 := le_antisymm hvω_le0 hω₀_v
      have h_nn : ∀ᵐ θ ∂(E.G.restrict stateSpace), 0 ≤ -(v θ * ω₀ θ) := by
        filter_upwards [hvω_nonpos] with θ hθ; linarith
      have h_int_nn : ∫ θ in stateSpace, -(v θ * ω₀ θ) ∂E.G = 0 := by
        rw [integral_neg, hvω_eq0, neg_zero]
      have hvω_ae0 := (integral_eq_zero_iff_of_nonneg_ae h_nn hvω_int.neg).mp h_int_nn
      have h_ae_ω0 : ∀ᵐ θ ∂(E.G.restrict stateSpace), ω₀ θ = 0 := by
        filter_upwards [hv_ae_neg, hvω_ae0] with θ hvn h0
        have h0' : v θ * ω₀ θ = 0 := neg_eq_zero.mp h0
        exact (mul_eq_zero.mp h0').resolve_left hvn.ne
      have h_u0 : ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G = 0 := by
        have h_ae_u0 : ∀ᵐ θ ∂(E.G.restrict stateSpace), E.u θ * ω₀ θ = 0 := by
          filter_upwards [h_ae_ω0] with θ hθ; simp [hθ]
        rw [integral_congr_ae h_ae_u0, integral_zero]
      linarith
    exact h_vω_neg_contr
  · let w : ℝ → ℝ := fun θ => θ + ηs * v θ
    have hw_conv : ConvexOn ℝ stateSpace w := by
      refine ⟨convex_Icc (-1) 1, fun x hx y hy c d hc hd hcd => ?_⟩
      have hv_ineq := hconv.2 hx hy hc hd hcd
      simp only [smul_eq_mul, w] at hv_ineq ⊢
      linarith [mul_le_mul_of_nonneg_left hv_ineq hηs_nn]
    have hw_eq : ∀ θ ∈ stateSpace, E.u θ + ηs * v θ = w θ := fun θ hθ => by simp [w, hu θ hθ]
    let N_strict : Set ℝ := {θ ∈ stateSpace | w θ < 0}
    let E0 : Set ℝ := {θ ∈ stateSpace | w θ = 0}
    let S_strict : Set ℝ := {θ ∈ stateSpace | 0 < w θ}
    by_cases hNs_ne : N_strict.Nonempty
    · obtain ⟨θ₀, hθ₀_mem⟩ := hNs_ne
      have hw_neg_conc : ConcaveOn ℝ stateSpace (fun θ => -w θ) := hw_conv.neg
      have hE0_fin : E0.Finite := by
        have h_eq_z : E0 = {θ ∈ stateSpace | (-w) θ = 0} := by ext θ; simp [E0]
        rw [h_eq_z]
        exact concave_zeros_finite hw_neg_conc hθ₀_mem.1 (neg_pos.mpr hθ₀_mem.2)
      have hE0_null : E.G E0 = 0 := hE0_fin.measure_zero E.G
      have hNs_conv : Convex ℝ N_strict := by
        intro x hx y hy c d hc hd hcd
        refine ⟨(convex_Icc (-1 : ℝ) 1) hx.1 hy.1 hc hd hcd, ?_⟩
        have h_ineq := hw_conv.2 hx.1 hy.1 hc hd hcd
        simp only [smul_eq_mul] at h_ineq ⊢
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · have hd1 : d = 1 := by linarith
          subst hd1; simpa using hy.2
        · have h_neg : c * w x + d * w y < 0 := by
            linarith [mul_neg_of_pos_of_neg hc_pos hx.2, mul_nonpos_of_nonneg_of_nonpos hd hy.2.le]
          exact h_ineq.trans_lt h_neg
      obtain ⟨ha_ss, hb_ss, hab, h_sd_Ns⟩ :=
        convex_subset_stateSpace_symmDiff_null E hE (fun _ h => h.1) hNs_conv ⟨θ₀, hθ₀_mem⟩
      let a := sInf N_strict
      let b := sSup N_strict
      have h_pair_null : E.G ({a, b} : Set ℝ) = 0 := by
        have h_le : E.G ({a, b} : Set ℝ) ≤ E.G {a} + E.G {b} := by
          rw [show ({a, b} : Set ℝ) = {a} ∪ {b} from rfl]; exact measure_union_le _ _
        rw [null_singleton E hE a, null_singleton E hE b, add_zero] at h_le
        exact le_antisymm h_le bot_le
      have h_sd_A : E.G (symmDiff A (tailSet a b)) = 0 := by
        have h_sub : symmDiff A (tailSet a b) ⊆
            (E0 ∪ ({a, b} : Set ℝ)) ∪ symmDiff N_strict (intervalSet a b) := by
          rintro θ (⟨hθA, hθT⟩ | ⟨hθT, hθA⟩)
          · have h_le := hA_hi hθA
            simp only [mem_ofPred_eq] at h_le
            have hθ_ss : θ ∈ stateSpace := h_le.1
            rw [hw_eq θ hθ_ss] at h_le
            have hθ_not_N : θ ∉ N_strict := fun h => h.2.not_ge h_le.2
            have hθ_in_I : θ ∈ intervalSet a b := by
              refine ⟨hθ_ss, ?_, ?_⟩
              · by_contra h_lt; push Not at h_lt; exact hθT ⟨hθ_ss, Or.inl h_lt.le⟩
              · by_contra h_lt; push Not at h_lt; exact hθT ⟨hθ_ss, Or.inr h_lt.le⟩
            exact Or.inr (Or.inr ⟨hθ_in_I, hθ_not_N⟩)
          · have hθ_ss : θ ∈ stateSpace := hθT.1
            by_cases hθE0 : θ ∈ E0
            · exact Or.inl (Or.inl hθE0)
            · by_cases hθ_ab : θ ∈ ({a, b} : Set ℝ)
              · exact Or.inl (Or.inr hθ_ab)
              · by_cases hθN : θ ∈ N_strict
                · have h_not_I : θ ∉ intervalSet a b := by
                    intro h_in
                    rcases hθT.2 with hle | hge
                    · exact hθ_ab (Or.inl (le_antisymm hle h_in.2.1))
                    · exact hθ_ab (Or.inr (le_antisymm h_in.2.2 hge))
                  exact Or.inr (Or.inl ⟨hθN, h_not_I⟩)
                · exfalso
                  have h_pos : 0 < w θ := lt_of_le_of_ne (not_lt.mp fun h => hθN ⟨hθ_ss, h⟩)
                    (fun h => hθE0 ⟨hθ_ss, h.symm⟩)
                  exact hθA (hA_lo ⟨hθ_ss, by rw [hw_eq θ hθ_ss]; exact h_pos⟩)
        have h_le1 : E.G ((E0 ∪ ({a, b} : Set ℝ)) ∪ symmDiff N_strict (intervalSet a b)) ≤
            E.G E0 + E.G ({a, b} : Set ℝ) + E.G (symmDiff N_strict (intervalSet a b)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        rw [hE0_null, h_pair_null, h_sd_Ns, add_zero, add_zero] at h_le1
        exact measure_mono_null h_sub (le_antisymm h_le1 bot_le)
      have hT_meas : MeasurableSet (tailSet a b) :=
        measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)
      have h_u_eq := setIntegral_congr_symmDiff_null E hE hA_meas hT_meas hA_sub inter_subset_left h_sd_A hE.u_meas hE.u_bdd
      have h_v_eq := setIntegral_congr_symmDiff_null E hE hA_meas hT_meas hA_sub inter_subset_left h_sd_A hv_meas hv_bdd
      refine ⟨a, b, ⟨by linarith [ha_ss.1], ha_ss.2⟩, ⟨by linarith [hb_ss.1], hb_ss.2⟩, hab, ?_, ?_⟩
      · exact hA_u.trans_eq h_u_eq
      · rw [← h_v_eq, hAv]
    · have hw_nn : ∀ θ ∈ stateSpace, 0 ≤ w θ := fun θ hθ =>
        not_lt.mp fun h => hNs_ne ⟨θ, hθ, h⟩
      by_cases hE0_ne : E0.Nonempty
      · have hE0_conv : Convex ℝ E0 := by
          intro x hx y hy c d hc hd hcd
          refine ⟨(convex_Icc (-1 : ℝ) 1) hx.1 hy.1 hc hd hcd, ?_⟩
          have hz_ss := (convex_Icc (-1 : ℝ) 1) hx.1 hy.1 hc hd hcd
          have h_ineq := hw_conv.2 hx.1 hy.1 hc hd hcd
          simp only [smul_eq_mul, hx.2, hy.2, mul_zero, add_zero] at h_ineq
          exact le_antisymm h_ineq (hw_nn _ hz_ss)
        obtain ⟨hc_ss, hd_ss, hcd, h_sd_E0⟩ :=
          convex_subset_stateSpace_symmDiff_null E hE (fun _ h => h.1) hE0_conv hE0_ne
        let c := sInf E0
        let d := sSup E0
        have h_pair_cd : E.G ({c, d} : Set ℝ) = 0 := by
          have h_le : E.G ({c, d} : Set ℝ) ≤ E.G {c} + E.G {d} := by
            rw [show ({c, d} : Set ℝ) = {c} ∪ {d} from rfl]; exact measure_union_le _ _
          rw [null_singleton E hE c, null_singleton E hE d, add_zero] at h_le
          exact le_antisymm h_le bot_le
        let U_nn : Set ℝ := {θ ∈ stateSpace | 0 ≤ v θ}
        have hU_ne : U_nn.Nonempty := by
          obtain ⟨θp, hθp_ss, hθp_pos⟩ := hE.v_pos l₀ hl₀
          exact ⟨θp, hθp_ss, hθp_pos.le⟩
        have hU_sub : U_nn ⊆ stateSpace := fun _ h => h.1
        have hU_bdd_abv : BddAbove U_nn := ⟨1, fun _ hx => (hU_sub hx).2⟩
        let z := sSup U_nn
        have hz_ss : z ∈ stateSpace := by
          obtain ⟨x₀, hx₀⟩ := hU_ne
          exact ⟨(hU_sub hx₀).1.trans (le_csSup hU_bdd_abv hx₀),
            csSup_le ⟨x₀, hx₀⟩ fun _ hx => (hU_sub hx).2⟩
        have hz_lt : ∀ θ ∈ stateSpace, θ < z → 0 ≤ v θ := fun θ hθ hθz => by
          obtain ⟨x, hxU, hθx⟩ := exists_lt_of_lt_csSup hU_ne hθz
          exact hxU.2.trans (hneg l₀ hl₀ hθ hxU.1 hθx.le)
        have hz_gt : ∀ θ ∈ stateSpace, z < θ → v θ < 0 := fun θ hθ hzθ => by
          by_contra h_ge; push Not at h_ge
          exact hzθ.not_ge (le_csSup hU_bdd_abv ⟨hθ, h_ge⟩)
        let B : Set ℝ := E0 ∩ {θ | 0 ≤ v θ}
        let Cset : Set ℝ := E0 ∩ {θ | v θ < 0}
        let S_str : Set ℝ := {θ ∈ stateSpace | 0 < w θ}
        have hSs_meas : MeasurableSet S_str :=
          measurableSet_Icc.inter (measurableSet_lt measurable_const (measurable_id.add (measurable_const.mul hv_meas)))
        have hE0_meas : MeasurableSet E0 :=
          measurableSet_Icc.inter (measurableSet_eq_fun (measurable_id.add (measurable_const.mul hv_meas)) measurable_const)
        have hB_meas : MeasurableSet B := hE0_meas.inter (measurableSet_le measurable_const hv_meas)
        have hC_meas : MeasurableSet Cset := hE0_meas.inter (measurableSet_lt hv_meas measurable_const)
        have hSs_v_bound : ∫ θ in S_str ∪ Cset, v θ ∂E.G ≤ 0 ∧ 0 ≤ ∫ θ in S_str ∪ B, v θ ∂E.G := by
          have hA_split : A = S_str ∪ (A ∩ B) ∪ (A ∩ Cset) := by
            ext θ
            constructor
            · intro hθA
              have h_le := hA_hi hθA
              simp only [mem_ofPred_eq] at h_le
              have hθ_ss : θ ∈ stateSpace := h_le.1
              rw [hw_eq θ hθ_ss] at h_le
              rcases lt_or_eq_of_le h_le.2 with hpos | heq0
              · exact Or.inl (Or.inl ⟨hθ_ss, hpos⟩)
              · have hθE0 : θ ∈ E0 := ⟨hθ_ss, heq0.symm⟩
                rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
                · exact Or.inl (Or.inr ⟨hθA, hθE0, hv_nn⟩)
                · exact Or.inr ⟨hθA, hθE0, hv_neg⟩
            · rintro ((h1 | h2) | h3)
              · exact hA_lo ⟨h1.1, by rw [hw_eq _ h1.1]; exact h1.2⟩
              · exact h2.1
              · exact h3.1
          have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
          have hAC_meas : MeasurableSet (A ∩ Cset) := hA_meas.inter hC_meas
          have hd_SB : Disjoint S_str (A ∩ B) := by
            rw [disjoint_left]; intro θ h1 h2; exact h1.2.ne' h2.2.1.2
          have hd_SC : Disjoint (S_str ∪ A ∩ B) (A ∩ Cset) := by
            rw [disjoint_left]; rintro θ (h1 | h2) h3
            · exact h1.2.ne' h3.2.1.2
            · linarith [show (0 : ℝ) ≤ v θ from h2.2.2, show v θ < 0 from h3.2.2]
          have hd_SC_full : Disjoint S_str Cset := by
            rw [disjoint_left]; intro θ h1 h2; exact h1.2.ne' h2.1.2
          have hd_SB_full : Disjoint S_str B := by
            rw [disjoint_left]; intro θ h1 h2; exact h1.2.ne' h2.1.2
          have h_sum_A : ∫ θ in A, v θ ∂E.G =
              ∫ θ in S_str, v θ ∂E.G + ∫ θ in A ∩ B, v θ ∂E.G + ∫ θ in A ∩ Cset, v θ ∂E.G := by
            conv_lhs => rw [hA_split]
            rw [setIntegral_union hd_SC hAC_meas
              ((hv_int.mono_set (fun _ h => h.1)).union (hv_int.mono_set (inter_subset_left.trans hA_sub)))
              (hv_int.mono_set (inter_subset_left.trans hA_sub)),
              setIntegral_union hd_SB hAB_meas (hv_int.mono_set (fun _ h => h.1))
                (hv_int.mono_set (inter_subset_left.trans hA_sub))]
          have h_AB_le_B : ∫ θ in A ∩ B, v θ ∂E.G ≤ ∫ θ in B, v θ ∂E.G :=
            setIntegral_mono_set (hv_int.mono_set (fun _ h => h.1.1))
              (ae_restrict_mem hB_meas |>.mono fun _ h => h.2) (HasSubset.Subset.eventuallyLE inter_subset_right)
          have h_C_le_AC : ∫ θ in Cset, v θ ∂E.G ≤ ∫ θ in A ∩ Cset, v θ ∂E.G := by
            have h_neg_mono : ∫ θ in A ∩ Cset, -v θ ∂E.G ≤ ∫ θ in Cset, -v θ ∂E.G :=
              setIntegral_mono_set ((hv_int.neg).mono_set (fun _ h => h.1.1))
                (ae_restrict_mem hC_meas |>.mono fun _ h => neg_nonneg.mpr (le_of_lt h.2))
                (HasSubset.Subset.eventuallyLE inter_subset_right)
            rw [integral_neg, integral_neg] at h_neg_mono
            linarith
          have h_AB_nn : 0 ≤ ∫ θ in A ∩ B, v θ ∂E.G :=
            setIntegral_nonneg hAB_meas fun _ h => h.2.2
          have h_AC_le0 : ∫ θ in A ∩ Cset, v θ ∂E.G ≤ 0 :=
            setIntegral_nonpos hAC_meas fun _ h => h.2.2.le
          have h_sum_SC : ∫ θ in S_str ∪ Cset, v θ ∂E.G =
              ∫ θ in S_str, v θ ∂E.G + ∫ θ in Cset, v θ ∂E.G :=
            setIntegral_union hd_SC_full hC_meas (hv_int.mono_set (fun _ h => h.1))
              (hv_int.mono_set (fun _ h => h.1.1))
          have h_sum_SB : ∫ θ in S_str ∪ B, v θ ∂E.G =
              ∫ θ in S_str, v θ ∂E.G + ∫ θ in B, v θ ∂E.G :=
            setIntegral_union hd_SB_full hB_meas (hv_int.mono_set (fun _ h => h.1))
              (hv_int.mono_set (fun _ h => h.1.1))
          constructor <;> linarith
        let t₀ : ℝ := max c (min d z)
        have ht₀_c : c ≤ t₀ := le_max_left _ _
        have ht₀_d : t₀ ≤ d := max_le hcd (min_le_left _ _)
        have h_triple_null : E.G ({c, d, z} : Set ℝ) = 0 := by
          have h_le1 : E.G ({c, d, z} : Set ℝ) ≤ E.G {c} + E.G ({d, z} : Set ℝ) := by
            rw [show ({c, d, z} : Set ℝ) = {c} ∪ {d, z} from rfl]; exact measure_union_le _ _
          have h_le2 : E.G ({d, z} : Set ℝ) ≤ E.G {d} + E.G {z} := by
            rw [show ({d, z} : Set ℝ) = {d} ∪ {z} from rfl]; exact measure_union_le _ _
          rw [null_singleton E hE d, null_singleton E hE z, add_zero] at h_le2
          have hdz0 : E.G ({d, z} : Set ℝ) = 0 := le_antisymm h_le2 bot_le
          rw [null_singleton E hE c, hdz0, add_zero] at h_le1
          exact le_antisymm h_le1 bot_le
        have hT_meas_fn : ∀ x y, MeasurableSet (tailSet x y) := fun x y =>
          measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)
        have h_sd_SC_null : E.G (symmDiff (S_str ∪ Cset) (tailSet c t₀)) = 0 := by
          have h_sub : symmDiff (S_str ∪ Cset) (tailSet c t₀) ⊆
              ({c, d, z} : Set ℝ) ∪ symmDiff E0 (intervalSet c d) := by
            rintro θ (⟨h1 | h2, hT⟩ | ⟨hT, hnot⟩)
            · by_contra h_out
              have hθ_ss := h1.1
              have h_nE0 : θ ∉ E0 := fun h => h1.2.ne' h.2
              have h_nI : θ ∉ intervalSet c d := fun h => h_out (Or.inr (Or.inr ⟨h, h_nE0⟩))
              have h_not_cd : θ ≠ c ∧ θ ≠ d := ⟨fun h => h_out (Or.inl (Or.inl h)),
                fun h => h_out (Or.inl (Or.inr (Or.inl h)))⟩
              have h_lt_or_gt : θ < c ∨ d < θ := by
                by_contra h_no; push Not at h_no
                exact h_nI ⟨hθ_ss, h_no.1, h_no.2⟩
              rcases h_lt_or_gt with hlt | hgt
              · exact hT ⟨hθ_ss, Or.inl hlt.le⟩
              · exact hT ⟨hθ_ss, Or.inr (ht₀_d.trans hgt.le)⟩
            · by_contra h_out
              have hθ_ss := h2.1.1
              have h_inI : θ ∈ intervalSet c d := by
                by_contra h_nI; exact h_out (Or.inr (Or.inl ⟨h2.1, h_nI⟩))
              have h_ne_z : θ ≠ z := fun h => h_out (Or.inl (Or.inr (Or.inr h)))
              have h_gt_z : z < θ := lt_of_le_of_ne (not_lt.mp fun h => (hz_lt θ hθ_ss h).not_gt h2.2) h_ne_z.symm
              have h_ge_t₀ : t₀ ≤ θ := by
                simp only [t₀, max_le_iff, min_le_iff]
                exact ⟨h_inI.2.1, Or.inr h_gt_z.le⟩
              exact hT ⟨hθ_ss, Or.inr h_ge_t₀⟩
            · by_contra h_out
              have hθ_ss := hT.1
              have h_ne_cdz : θ ≠ c ∧ θ ≠ d ∧ θ ≠ z := ⟨fun h => h_out (Or.inl (Or.inl h)),
                fun h => h_out (Or.inl (Or.inr (Or.inl h))),
                fun h => h_out (Or.inl (Or.inr (Or.inr h)))⟩
              rcases hT.2 with hle | hge
              · have h_lt_c : θ < c := lt_of_le_of_ne hle h_ne_cdz.1
                have h_nI : θ ∉ intervalSet c d := fun h => h_lt_c.not_ge h.2.1
                have h_nE0 : θ ∉ E0 := fun h => h_out (Or.inr (Or.inl ⟨h, h_nI⟩))
                have h_pos : 0 < w θ := lt_of_le_of_ne (hw_nn θ hθ_ss) (fun h => h_nE0 ⟨hθ_ss, h.symm⟩)
                exact hnot (Or.inl ⟨hθ_ss, h_pos⟩)
              · by_cases hgt_d : d < θ
                · have h_nI : θ ∉ intervalSet c d := fun h => hgt_d.not_ge h.2.2
                  have h_nE0 : θ ∉ E0 := fun h => h_out (Or.inr (Or.inl ⟨h, h_nI⟩))
                  have h_pos : 0 < w θ := lt_of_le_of_ne (hw_nn θ hθ_ss) (fun h => h_nE0 ⟨hθ_ss, h.symm⟩)
                  exact hnot (Or.inl ⟨hθ_ss, h_pos⟩)
                · have h_le_d : θ ≤ d := not_lt.mp hgt_d
                  have h_ge_c : c ≤ θ := ht₀_c.trans hge
                  have h_inI : θ ∈ intervalSet c d := ⟨hθ_ss, h_ge_c, h_le_d⟩
                  have h_inE0 : θ ∈ E0 := by
                    by_contra h_nE0; exact h_out (Or.inr (Or.inr ⟨h_inI, h_nE0⟩))
                  have h_lt_d : θ < d := lt_of_le_of_ne h_le_d h_ne_cdz.2.1
                  have h_gt_z : z < θ := by
                    have h_min : min d z ≤ θ := by
                      have : min d z ≤ t₀ := le_max_right _ _
                      exact this.trans hge
                    rcases min_cases d z with ⟨hm, _⟩ | ⟨hm, _⟩
                    · exfalso; linarith
                    · rw [hm] at h_min; exact lt_of_le_of_ne h_min h_ne_cdz.2.2.symm
                  exact hnot (Or.inr ⟨h_inE0, hz_gt θ hθ_ss h_gt_z⟩)
          have h_le : E.G (({c, d, z} : Set ℝ) ∪ symmDiff E0 (intervalSet c d)) ≤
              E.G {c, d, z} + E.G (symmDiff E0 (intervalSet c d)) := measure_union_le _ _
          rw [h_triple_null, h_sd_E0, add_zero] at h_le
          exact measure_mono_null h_sub (le_antisymm h_le bot_le)
        have h_sd_SB_null : E.G (symmDiff (S_str ∪ B) (tailSet t₀ d)) = 0 := by
          have h_sub : symmDiff (S_str ∪ B) (tailSet t₀ d) ⊆
              ({c, d, z} : Set ℝ) ∪ symmDiff E0 (intervalSet c d) := by
            rintro θ (⟨h1 | h2, hT⟩ | ⟨hT, hnot⟩)
            · by_contra h_out
              have hθ_ss := h1.1
              have h_nE0 : θ ∉ E0 := fun h => h1.2.ne' h.2
              have h_nI : θ ∉ intervalSet c d := fun h => h_out (Or.inr (Or.inr ⟨h, h_nE0⟩))
              rcases not_and_or.mp (fun (h : c ≤ θ ∧ θ ≤ d) => h_nI ⟨hθ_ss, h.1, h.2⟩) with hlt | hgt
              · exact hT ⟨hθ_ss, Or.inl ((not_le.mp hlt).le.trans ht₀_c)⟩
              · exact hT ⟨hθ_ss, Or.inr (not_le.mp hgt).le⟩
            · by_contra h_out
              have hθ_ss := h2.1.1
              have h_inI : θ ∈ intervalSet c d := by
                by_contra h_nI; exact h_out (Or.inr (Or.inl ⟨h2.1, h_nI⟩))
              have h_ne_z : θ ≠ z := fun h => h_out (Or.inl (Or.inr (Or.inr h)))
              have h_lt_z : θ < z := lt_of_le_of_ne (not_lt.mp fun h => (hz_gt θ hθ_ss h).not_ge h2.2) h_ne_z
              have h_le_t₀ : θ ≤ t₀ := le_max_of_le_right (le_min h_inI.2.2 h_lt_z.le)
              exact hT ⟨hθ_ss, Or.inl h_le_t₀⟩
            · by_contra h_out
              have hθ_ss := hT.1
              have h_ne_cdz : θ ≠ c ∧ θ ≠ d ∧ θ ≠ z := ⟨fun h => h_out (Or.inl (Or.inl h)),
                fun h => h_out (Or.inl (Or.inr (Or.inl h))),
                fun h => h_out (Or.inl (Or.inr (Or.inr h)))⟩
              rcases hT.2 with hle | hge
              · by_cases hlt_c : θ < c
                · have h_nI : θ ∉ intervalSet c d := fun h => hlt_c.not_ge h.2.1
                  have h_nE0 : θ ∉ E0 := fun h => h_out (Or.inr (Or.inl ⟨h, h_nI⟩))
                  have h_pos : 0 < w θ := lt_of_le_of_ne (hw_nn θ hθ_ss) (fun h => h_nE0 ⟨hθ_ss, h.symm⟩)
                  exact hnot (Or.inl ⟨hθ_ss, h_pos⟩)
                · have h_ge_c : c ≤ θ := not_lt.mp hlt_c
                  have h_le_d : θ ≤ d := hle.trans ht₀_d
                  have h_inI : θ ∈ intervalSet c d := ⟨hθ_ss, h_ge_c, h_le_d⟩
                  have h_inE0 : θ ∈ E0 := by
                    by_contra h_nE0; exact h_out (Or.inr (Or.inr ⟨h_inI, h_nE0⟩))
                  have h_gt_c : c < θ := lt_of_le_of_ne h_ge_c h_ne_cdz.1.symm
                  have h_lt_z : θ < z := by
                    have h_le_m : θ ≤ min d z := by
                      dsimp only [t₀] at hle
                      rcases max_cases c (min d z) with ⟨hm, _⟩ | ⟨hm, _⟩
                      · rw [hm] at hle; exact absurd hle (not_le_of_gt h_gt_c)
                      · rw [hm] at hle; exact hle
                    have h_le_z := h_le_m.trans (min_le_right _ _)
                    exact lt_of_le_of_ne h_le_z h_ne_cdz.2.2
                  exact hnot (Or.inr ⟨h_inE0, hz_lt θ hθ_ss h_lt_z⟩)
              · have h_gt_d : d < θ := lt_of_le_of_ne hge h_ne_cdz.2.1.symm
                have h_nI : θ ∉ intervalSet c d := fun h => h_gt_d.not_ge h.2.2
                have h_nE0 : θ ∉ E0 := fun h => h_out (Or.inr (Or.inl ⟨h, h_nI⟩))
                have h_pos : 0 < w θ := lt_of_le_of_ne (hw_nn θ hθ_ss) (fun h => h_nE0 ⟨hθ_ss, h.symm⟩)
                exact hnot (Or.inl ⟨hθ_ss, h_pos⟩)
          have h_le : E.G (({c, d, z} : Set ℝ) ∪ symmDiff E0 (intervalSet c d)) ≤
              E.G {c, d, z} + E.G (symmDiff E0 (intervalSet c d)) := measure_union_le _ _
          rw [h_triple_null, h_sd_E0, add_zero] at h_le
          exact measure_mono_null h_sub (le_antisymm h_le bot_le)
        have h_sd_S_null : E.G (symmDiff S_str (tailSet c d)) = 0 := by
          have h_sub : symmDiff S_str (tailSet c d) ⊆
              ({c, d} : Set ℝ) ∪ symmDiff E0 (intervalSet c d) := by
            rintro θ (⟨h1, hT⟩ | ⟨hT, hnot⟩)
            · by_contra h_out
              have hθ_ss := h1.1
              have h_nE0 : θ ∉ E0 := fun h => h1.2.ne' h.2
              have h_nI : θ ∉ intervalSet c d := fun h => h_out (Or.inr (Or.inr ⟨h, h_nE0⟩))
              rcases not_and_or.mp (fun (h : c ≤ θ ∧ θ ≤ d) => h_nI ⟨hθ_ss, h.1, h.2⟩) with hlt | hgt
              · exact hT ⟨hθ_ss, Or.inl (not_le.mp hlt).le⟩
              · exact hT ⟨hθ_ss, Or.inr (not_le.mp hgt).le⟩
            · by_contra h_out
              have hθ_ss := hT.1
              have h_ne_c : θ ≠ c := fun h => h_out (Or.inl (Or.inl h))
              have h_ne_d : θ ≠ d := fun h => h_out (Or.inl (Or.inr h))
              have h_nI : θ ∉ intervalSet c d := fun h => by
                rcases hT.2 with hle | hge
                · exact h_ne_c (le_antisymm hle h.2.1)
                · exact h_ne_d (le_antisymm h.2.2 hge)
              have h_nE0 : θ ∉ E0 := fun h => h_out (Or.inr (Or.inl ⟨h, h_nI⟩))
              have h_pos : 0 < w θ := lt_of_le_of_ne (hw_nn θ hθ_ss) (fun h => h_nE0 ⟨hθ_ss, h.symm⟩)
              exact hnot ⟨hθ_ss, h_pos⟩
          have h_le : E.G (({c, d} : Set ℝ) ∪ symmDiff E0 (intervalSet c d)) ≤
              E.G {c, d} + E.G (symmDiff E0 (intervalSet c d)) := measure_union_le _ _
          rw [h_pair_cd, h_sd_E0, add_zero] at h_le
          exact measure_mono_null h_sub (le_antisymm h_le bot_le)
        have hv_SC : ∫ θ in tailSet c t₀, v θ ∂E.G ≤ 0 := by
          rw [← setIntegral_congr_symmDiff_null E hE (hSs_meas.union hC_meas) (hT_meas_fn c t₀)
            (union_subset (fun _ h => h.1) (fun _ h => h.1.1)) inter_subset_left h_sd_SC_null hv_meas hv_bdd]
          exact hSs_v_bound.1
        have hv_SB : 0 ≤ ∫ θ in tailSet t₀ d, v θ ∂E.G := by
          rw [← setIntegral_congr_symmDiff_null E hE (hSs_meas.union hB_meas) (hT_meas_fn t₀ d)
            (union_subset (fun _ h => h.1) (fun _ h => h.1.1)) inter_subset_left h_sd_SB_null hv_meas hv_bdd]
          exact hSs_v_bound.2
        have h_finish_T : ∀ a₁ b₁ : ℝ, a₁ ∈ stateSpace → b₁ ∈ stateSpace → a₁ ≤ b₁ →
            (tailSet c d ⊆ tailSet a₁ b₁) →
            ∫ θ in tailSet a₁ b₁, v θ ∂E.G = 0 →
            ∃ a b : ℝ, a ∈ Icc (-2 : ℝ) 1 ∧ b ∈ Icc (-2 : ℝ) 1 ∧ a ≤ b ∧
              ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in tailSet a b, E.u θ ∂E.G ∧
              0 ≤ ∫ θ in tailSet a b, E.v θ l₀ ∂E.G := by
          intro a₁ b₁ ha₁ hb₁ ha₁b₁ h_sub_T hv_T
          let T := tailSet a₁ b₁
          have hT_meas : MeasurableSet T := hT_meas_fn a₁ b₁
          have hT_sub : T ⊆ stateSpace := inter_subset_left
          have hw_int : IntegrableOn w stateSpace E.G :=
            (integrableOn_stateSpace_of_bounded measurable_id ⟨1, fun θ hθ => abs_le.mpr ⟨hθ.1, hθ.2⟩⟩).add
              (hv_int.const_mul ηs)
          have hω₀_int_u : IntegrableOn (fun θ => E.u θ * ω₀ θ) stateSpace E.G := by
            obtain ⟨C, hC⟩ := hE.u_bdd
            refine integrableOn_stateSpace_of_bounded (hE.u_meas.mul hω₀.1) ⟨max C 0, fun θ hθ => ?_⟩
            rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
            calc |E.u θ| * ω₀ θ ≤ |E.u θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
              _ = |E.u θ| := mul_one _
              _ ≤ C := hC θ hθ
              _ ≤ max C 0 := le_max_left _ _
          have hω₀_int_v : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
            refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀.1) ⟨max C_v 0, fun θ hθ => ?_⟩
            rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
            calc |v θ| * ω₀ θ ≤ |v θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
              _ = |v θ| := mul_one _
              _ ≤ C_v := hCv θ hθ l₀ hl₀
              _ ≤ max C_v 0 := le_max_left _ _
          have hwω₀_int : IntegrableOn (fun θ => w θ * ω₀ θ) stateSpace E.G := by
            refine integrableOn_stateSpace_of_bounded
              ((measurable_id.add (measurable_const.mul hv_meas)).mul hω₀.1)
              ⟨1 + |ηs| * C_v, fun θ hθ => ?_⟩
            rw [abs_mul, abs_of_nonneg (hω₀.2 θ).1]
            have hw_bd : |w θ| ≤ 1 + |ηs| * C_v := by
              dsimp [w]
              calc |θ + ηs * v θ| ≤ |θ| + |ηs * v θ| := abs_add_le _ _
                _ = |θ| + |ηs| * |v θ| := by rw [abs_mul]
                _ ≤ 1 + |ηs| * C_v := add_le_add (abs_le.mpr hθ)
                  (mul_le_mul_of_nonneg_left (hCv θ hθ l₀ hl₀) (abs_nonneg _))
            calc |w θ| * ω₀ θ ≤ |w θ| * 1 := mul_le_mul_of_nonneg_left (hω₀.2 θ).2 (abs_nonneg _)
              _ = |w θ| := mul_one _
              _ ≤ 1 + |ηs| * C_v := hw_bd
          have h_ae_ineq : ∀ᵐ θ ∂(E.G.restrict stateSpace), w θ * ω₀ θ ≤ T.indicator w θ := by
            have h_ae_S : ∀ᵐ θ ∂E.G, θ ∉ symmDiff S_str (tailSet c d) := ae_iff.mpr (by simpa using h_sd_S_null)
            filter_upwards [ae_restrict_mem measurableSet_stateSpace, ae_restrict_of_ae h_ae_S] with θ hθ h_sd
            by_cases hθT : θ ∈ T
            · rw [indicator_of_mem hθT]
              exact mul_le_of_le_one_right (hw_nn θ hθ) (hω₀.2 θ).2
            · rw [indicator_of_notMem hθT]
              have h_nTcd : θ ∉ tailSet c d := fun h => hθT (h_sub_T h)
              have h_nS : θ ∉ S_str := fun h => h_sd (Or.inl ⟨h, h_nTcd⟩)
              have hw0 : w θ = 0 := le_antisymm (not_lt.mp fun h => h_nS ⟨hθ, h⟩) (hw_nn θ hθ)
              rw [hw0, zero_mul]
          have h_int_ineq := integral_mono_ae hwω₀_int (hw_int.indicator hT_meas) h_ae_ineq
          have h_lhs : ∫ θ in stateSpace, w θ * ω₀ θ ∂E.G =
              ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G + ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := by
            have h_eq : ∫ θ in stateSpace, w θ * ω₀ θ ∂E.G =
                ∫ θ in stateSpace, (E.u θ * ω₀ θ + ηs * (v θ * ω₀ θ)) ∂E.G := by
              refine setIntegral_congr_fun measurableSet_stateSpace fun θ hθ => ?_
              simp [w, hu θ hθ]; ring
            rw [h_eq, integral_add hω₀_int_u (hω₀_int_v.const_mul ηs), integral_const_mul]
          have h_rhs : ∫ θ in stateSpace, T.indicator w θ ∂E.G =
              ∫ θ in T, E.u θ ∂E.G + ηs * ∫ θ in T, v θ ∂E.G := by
            rw [setIntegral_indicator hT_meas, inter_eq_self_of_subset_right hT_sub]
            have h_eq : ∫ θ in T, w θ ∂E.G = ∫ θ in T, (E.u θ + ηs * v θ) ∂E.G := by
              refine setIntegral_congr_fun hT_meas fun θ hθ => ?_
              simp [w, hu θ (hT_sub hθ)]
            rw [h_eq, integral_add (hu_int.mono_set hT_sub) ((hv_int.mono_set hT_sub).const_mul ηs),
              integral_const_mul]
          rw [h_lhs, h_rhs, hv_T, mul_zero, add_zero] at h_int_ineq
          refine ⟨a₁, b₁, ⟨by linarith [ha₁.1], ha₁.2⟩, ⟨by linarith [hb₁.1], hb₁.2⟩, ha₁b₁, ?_, hv_T.ge⟩
          linarith [mul_nonneg hηs_nn hω₀_v]
        by_cases hv_S : 0 ≤ ∫ θ in tailSet c d, v θ ∂E.G
        · have h_cont := continuous_setIntegral_tailSet_right E hE c hv_meas hv_bdd
          have h_mem : (0 : ℝ) ∈ Icc (∫ θ in tailSet c t₀, v θ ∂E.G) (∫ θ in tailSet c d, v θ ∂E.G) :=
            ⟨hv_SC, hv_S⟩
          obtain ⟨b₁, hb₁_mem, hb₁_eq⟩ :=
            intermediate_value_Icc ht₀_d h_cont.continuousOn h_mem
          refine h_finish_T c b₁ hc_ss ?_ (ht₀_c.trans hb₁_mem.1) ?_ hb₁_eq
          · exact ⟨hc_ss.1.trans (ht₀_c.trans hb₁_mem.1), hb₁_mem.2.trans hd_ss.2⟩
          · intro θ ⟨hθ, h_or⟩
            refine ⟨hθ, ?_⟩
            rcases h_or with hle | hge
            · exact Or.inl hle
            · exact Or.inr (hb₁_mem.2.trans hge)
        · push Not at hv_S
          have h_cont := continuous_setIntegral_tailSet_left E hE d hv_meas hv_bdd
          have h_mem : (0 : ℝ) ∈ Icc (∫ θ in tailSet c d, v θ ∂E.G) (∫ θ in tailSet t₀ d, v θ ∂E.G) :=
            ⟨hv_S.le, hv_SB⟩
          obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ :=
            intermediate_value_Icc ht₀_c h_cont.continuousOn h_mem
          refine h_finish_T a₁ d ?_ hd_ss (ha₁_mem.2.trans ht₀_d) ?_ ha₁_eq
          · exact ⟨hc_ss.1.trans ha₁_mem.1, (ha₁_mem.2.trans ht₀_d).trans hd_ss.2⟩
          · intro θ ⟨hθ, h_or⟩
            refine ⟨hθ, ?_⟩
            rcases h_or with hle | hge
            · exact Or.inl (hle.trans ha₁_mem.1)
            · exact Or.inr hge
      · have h_all_pos : ∀ θ ∈ stateSpace, 0 < w θ := fun θ hθ =>
          lt_of_le_of_ne (hw_nn θ hθ) (fun h => hE0_ne ⟨θ, hθ, h.symm⟩)
        have hA_eq_ss : A = stateSpace := by
          ext θ
          constructor
          · exact fun h => hA_sub h
          · intro hθ; exact hA_lo ⟨hθ, by rw [hw_eq θ hθ]; exact h_all_pos θ hθ⟩
        have h_ss_tail : stateSpace = tailSet (-1) (-1) := by
          ext θ
          simp only [tailSet, stateSpace, mem_inter_iff, mem_Icc, mem_union, mem_Iic, mem_Ici]
          constructor
          · intro hθ; exact ⟨hθ, Or.inr hθ.1⟩
          · exact fun h => h.1
        have hA_u' : ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G ≤ ∫ θ in tailSet (-1) (-1), E.u θ ∂E.G :=
          calc ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G
            _ ≤ ∫ θ in A, E.u θ ∂E.G := hA_u
            _ = ∫ θ in tailSet (-1) (-1), E.u θ ∂E.G := by rw [hA_eq_ss, h_ss_tail]
        have hA_v' : 0 ≤ ∫ θ in tailSet (-1) (-1), v θ ∂E.G :=
          calc (0 : ℝ)
            _ ≤ ∫ θ in A, v θ ∂E.G := hA_v
            _ = ∫ θ in tailSet (-1) (-1), v θ ∂E.G := by rw [hA_eq_ss, h_ss_tail]
        exact ⟨-1, -1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl, hA_u', hA_v'⟩

private lemma theorem_4_concave (E : Env) (hE : E.Standing) (hu : E.UIsState) (hneg : E.NegativelyAligned)
    (hconc : ∀ l ∈ E.Λ, ConcaveOn ℝ stateSpace (fun θ => E.v θ l)) :
    ∃ Θ₁, E.SolvesPStar Θ₁ ∧
      (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θs < θss ∧ θs ≤ 0 ∧ 0 ≤ θss ∧ Θ₁ = intervalSet θs θss) := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Θ_star, hΘ_star_sol⟩ := exists_PStar_sol E hE
  obtain ⟨⟨hΘ_star_meas, hΘ_star_sub, hΘ_star_ic⟩, hΘ_star_max⟩ := hΘ_star_sol
  by_cases hJ_le0 : E.J Θ_star ≤ 0
  · refine ⟨∅, ⟨⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩, fun Θ₁' hΘ₁' => ?_⟩, Or.inl rfl⟩
    have hJ0 : E.J ∅ = 0 := by simp [Env.J]
    rw [hJ0]
    exact (hΘ_star_max Θ₁' hΘ₁').trans hJ_le0
  · push Not at hJ_le0
    let acc : Set ℝ := {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ_star, E.v θ l ∂E.G}
    have hF_pos : 0 < E.F.real acc := by
      by_contra h_le
      have h0 : E.F.real acc = 0 := le_antisymm (not_lt.mp h_le) measureReal_nonneg
      have hJ0 : E.J Θ_star = 0 := by simp [Env.J, acc, h0]
      linarith
    have hu_pos : 0 < ∫ θ in Θ_star, E.u θ ∂E.G := by
      by_contra h_le
      push Not at h_le
      have h_le0 : E.J Θ_star ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_le measureReal_nonneg
      linarith
    have hΘ_star_ne : Θ_star ≠ ∅ := by intro h; rw [h, setIntegral_empty] at hu_pos; linarith
    have hΘ_star_compl_ic := hΘ_star_ic hΘ_star_ne
    have hacc_ne : acc.Nonempty := by
      by_contra h_em
      rw [Set.not_nonempty_iff_eq_empty] at h_em
      simp [h_em] at hF_pos
    let ω₀ : ℝ → ℝ := Θ_star.indicator (fun _ => (1 : ℝ))
    have hω₀ : IsProposalRule ω₀ := ⟨measurable_const.indicator hΘ_star_meas, fun θ => by
      by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]⟩
    have hω₀_u_eq : ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G = ∫ θ in Θ_star, E.u θ ∂E.G := by
      have h_fn : (fun θ => E.u θ * ω₀ θ) = Θ_star.indicator E.u := by
        ext θ; by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]
      rw [h_fn, setIntegral_indicator hΘ_star_meas, inter_eq_self_of_subset_right hΘ_star_sub]
    have hω₀_v_eq : ∀ l, ∫ θ in stateSpace, E.v θ l * ω₀ θ ∂E.G = ∫ θ in Θ_star, E.v θ l ∂E.G := by
      intro l
      have h_fn : (fun θ => E.v θ l * ω₀ θ) = Θ_star.indicator (fun θ => E.v θ l) := by
        ext θ; by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]
      rw [h_fn, setIntegral_indicator hΘ_star_meas, inter_eq_self_of_subset_right hΘ_star_sub]
    have h_pstar_of_interval : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (0 : ℝ) 1 →
        ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in intervalSet a b, E.u θ ∂E.G →
        (∀ l ∈ acc, 0 ≤ ∫ θ in intervalSet a b, E.v θ l ∂E.G) →
        E.SolvesPStar (intervalSet a b) ∧ a < b := by
      intro a b _ _ hu_le h_acc_sub
      let I := intervalSet a b
      have hI_meas : MeasurableSet I := measurableSet_stateSpace.inter measurableSet_Icc
      have hI_sub : I ⊆ stateSpace := inter_subset_left
      have hu_I_pos : 0 < ∫ θ in I, E.u θ ∂E.G := hu_pos.trans_le hu_le
      have ha_lt_b : a < b := by
        by_contra h_ge
        push Not at h_ge
        rcases eq_or_lt_of_le h_ge with hab_eq | h_gt
        · have h_sub_sing : I ⊆ ({a} : Set ℝ) := fun θ h => le_antisymm (h.2.2.trans hab_eq.le) h.2.1
          have h_null : E.G I = 0 := measure_mono_null h_sub_sing (null_singleton E hE a)
          have h0 : ∫ θ in I, E.u θ ∂E.G = 0 := by
            rw [Measure.restrict_eq_zero.mpr h_null, integral_zero_measure]
          linarith
        · have h_em : I = ∅ := by
            ext θ; simp only [I, intervalSet, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
            rintro ⟨_, h1, h2⟩; linarith
          have h0 : ∫ θ in I, E.u θ ∂E.G = 0 := by simp [h_em]
          linarith
      have hI_feas : E.PStarFeasible I := by
        refine ⟨hI_meas, hI_sub, fun _ => ?_⟩
        have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
        have h_split_Θ : ∫ θ in stateSpace, E.u θ ∂E.G =
            ∫ θ in Θ_star, E.u θ ∂E.G + ∫ θ in stateSpace \ Θ_star, E.u θ ∂E.G := by
          rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_stateSpace.diff hΘ_star_meas)
            (hu_int.mono_set hΘ_star_sub) (hu_int.mono_set diff_subset), union_diff_cancel hΘ_star_sub]
        have h_split_I : ∫ θ in stateSpace, E.u θ ∂E.G =
            ∫ θ in I, E.u θ ∂E.G + ∫ θ in stateSpace \ I, E.u θ ∂E.G := by
          rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_stateSpace.diff hI_meas)
            (hu_int.mono_set hI_sub) (hu_int.mono_set diff_subset), union_diff_cancel hI_sub]
        linarith
      have h_acc_le : E.F.real acc ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in I, E.v θ l ∂E.G} :=
        measureReal_mono (fun l hl => ⟨hl.1, h_acc_sub l hl⟩) (measure_ne_top E.F _)
      have hJ_le : E.J Θ_star ≤ E.J I := by
        dsimp only [Env.J]
        exact mul_le_mul hu_le h_acc_le measureReal_nonneg hu_I_pos.le
      refine ⟨⟨hI_feas, fun Θ₁' hΘ₁' => (hΘ_star_max Θ₁' hΘ₁').trans hJ_le⟩, ha_lt_b⟩
    rcases acc_min_or_antitone_cofinal hacc_ne with ⟨l₀, hl₀_acc, hl₀_min⟩ | ⟨lseq, hlseq_acc, hlseq_anti, hlseq_cofinal⟩
    · obtain ⟨a, b, ha, hb, _, hu_le, hv_nn⟩ := concave_dominates_single E hE hu hneg hl₀_acc.1
        (hconc l₀ hl₀_acc.1) hω₀ (hω₀_u_eq.symm ▸ hu_pos) (hω₀_v_eq l₀ ▸ hl₀_acc.2)
      rw [hω₀_u_eq] at hu_le
      have h_acc_sub : ∀ l ∈ acc, 0 ≤ ∫ θ in intervalSet a b, E.v θ l ∂E.G := by
        intro l hl
        refine le_trans hv_nn (setIntegral_mono_on ?_ ?_ (measurableSet_stateSpace.inter measurableSet_Icc) fun θ hθ => ?_)
        · obtain ⟨C_v, hCv⟩ := hE.v_bdd
          exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ l₀ hl₀_acc.1⟩ |>.mono_set inter_subset_left
        · obtain ⟨C_v, hCv⟩ := hE.v_bdd
          exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ l hl.1⟩ |>.mono_set inter_subset_left
        · exact (hE.v_strictMono θ hθ.1).monotoneOn hl₀_acc.1 hl.1 (hl₀_min l hl)
      obtain ⟨h_sol, ha_lt_b⟩ := h_pstar_of_interval a b ha hb hu_le h_acc_sub
      exact ⟨intervalSet a b, h_sol, Or.inr ⟨a, b, ha_lt_b, ha.2, hb.1, rfl⟩⟩
    · have h_step : ∀ n : ℕ, ∃ p : ℝ × ℝ, p ∈ (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) ∧
          ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in intervalSet p.1 p.2, E.u θ ∂E.G ∧
          0 ≤ ∫ θ in intervalSet p.1 p.2, E.v θ (lseq n) ∂E.G := by
        intro n
        obtain ⟨a, b, ha, hb, _, hu_le, hv_nn⟩ := concave_dominates_single E hE hu hneg (hlseq_acc n).1
          (hconc (lseq n) (hlseq_acc n).1) hω₀ (hω₀_u_eq.symm ▸ hu_pos) (hω₀_v_eq (lseq n) ▸ (hlseq_acc n).2)
        rw [hω₀_u_eq] at hu_le
        exact ⟨(a, b), ⟨ha, hb⟩, hu_le, hv_nn⟩
      choose p hp_mem hp_u hp_v using h_step
      have hK_comp : IsCompact (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨⟨a_star, b_star⟩, ⟨ha_star, hb_star⟩, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hp_mem
      have ha_lim : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 a_star) := continuous_fst.continuousAt.tendsto.comp hφ_lim
      have hb_lim : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 b_star) := continuous_snd.continuousAt.tendsto.comp hφ_lim
      have hu_lim := tendsto_setIntegral_intervalSet E hE hE.u_meas hE.u_bdd ha_lim hb_lim
      have hu_le : ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in intervalSet a_star b_star, E.u θ ∂E.G :=
        ge_of_tendsto hu_lim (Filter.Eventually.of_forall fun n => hp_u (φ n))
      have h_acc_sub : ∀ l ∈ acc, 0 ≤ ∫ θ in intervalSet a_star b_star, E.v θ l ∂E.G := by
        intro l hl
        obtain ⟨N, hN⟩ := hlseq_cofinal l hl
        obtain ⟨C_v, hCv⟩ := hE.v_bdd
        have hv_meas : Measurable (fun θ => E.v θ l) := hE.v_meas.comp (measurable_id.prodMk measurable_const)
        have hv_bdd : ∃ C, ∀ θ ∈ stateSpace, |E.v θ l| ≤ C := ⟨C_v, fun θ hθ => hCv θ hθ l hl.1⟩
        have hv_lim := tendsto_setIntegral_intervalSet E hE hv_meas hv_bdd ha_lim hb_lim
        refine ge_of_tendsto hv_lim (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hl_le : lseq (φ n) ≤ l := (hlseq_anti (hn.trans (hφ_mono.id_le n))).trans hN
        have hv_n := hp_v (φ n)
        refine hv_n.trans (setIntegral_mono_on ?_ ?_ (measurableSet_stateSpace.inter measurableSet_Icc) fun θ hθ => ?_)
        · exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ (lseq (φ n)) (hlseq_acc (φ n)).1⟩ |>.mono_set inter_subset_left
        · exact integrableOn_stateSpace_of_bounded hv_meas hv_bdd |>.mono_set inter_subset_left
        · exact (hE.v_strictMono θ hθ.1).monotoneOn (hlseq_acc (φ n)).1 hl.1 hl_le
      obtain ⟨h_sol, ha_lt_b⟩ := h_pstar_of_interval a_star b_star ha_star hb_star hu_le h_acc_sub
      exact ⟨intervalSet a_star b_star, h_sol, Or.inr ⟨a_star, b_star, ha_lt_b, ha_star.2, hb_star.1, rfl⟩⟩

private lemma theorem_4_convex (E : Env) (hE : E.Standing) (hu : E.UIsState) (hneg : E.NegativelyAligned)
    (hconv : ∀ l ∈ E.Λ, ConvexOn ℝ stateSpace (fun θ => E.v θ l)) :
    ∃ Θ₁, E.SolvesPStar Θ₁ ∧
      (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θss ≤ θs ∧ Θ₁ = tailSet θss θs) := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Θ_star, hΘ_star_sol⟩ := exists_PStar_sol E hE
  obtain ⟨⟨hΘ_star_meas, hΘ_star_sub, hΘ_star_ic⟩, hΘ_star_max⟩ := hΘ_star_sol
  by_cases hJ_le0 : E.J Θ_star ≤ 0
  · refine ⟨∅, ⟨⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩, fun Θ₁' hΘ₁' => ?_⟩, Or.inl rfl⟩
    have hJ0 : E.J ∅ = 0 := by simp [Env.J]
    rw [hJ0]
    exact (hΘ_star_max Θ₁' hΘ₁').trans hJ_le0
  · push Not at hJ_le0
    let acc : Set ℝ := {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ_star, E.v θ l ∂E.G}
    have hF_pos : 0 < E.F.real acc := by
      by_contra h_le
      have h0 : E.F.real acc = 0 := le_antisymm (not_lt.mp h_le) measureReal_nonneg
      have hJ0 : E.J Θ_star = 0 := by simp [Env.J, acc, h0]
      linarith
    have hu_pos : 0 < ∫ θ in Θ_star, E.u θ ∂E.G := by
      by_contra h_le
      push Not at h_le
      have h_le0 : E.J Θ_star ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_le measureReal_nonneg
      linarith
    have hΘ_star_ne : Θ_star ≠ ∅ := by intro h; rw [h, setIntegral_empty] at hu_pos; linarith
    have hΘ_star_compl_ic := hΘ_star_ic hΘ_star_ne
    have hacc_ne : acc.Nonempty := by
      by_contra h_em
      rw [Set.not_nonempty_iff_eq_empty] at h_em
      simp [h_em] at hF_pos
    let ω₀ : ℝ → ℝ := Θ_star.indicator (fun _ => (1 : ℝ))
    have hω₀ : IsProposalRule ω₀ := ⟨measurable_const.indicator hΘ_star_meas, fun θ => by
      by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]⟩
    have hω₀_u_eq : ∫ θ in stateSpace, E.u θ * ω₀ θ ∂E.G = ∫ θ in Θ_star, E.u θ ∂E.G := by
      have h_fn : (fun θ => E.u θ * ω₀ θ) = Θ_star.indicator E.u := by
        ext θ; by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]
      rw [h_fn, setIntegral_indicator hΘ_star_meas, inter_eq_self_of_subset_right hΘ_star_sub]
    have hω₀_v_eq : ∀ l, ∫ θ in stateSpace, E.v θ l * ω₀ θ ∂E.G = ∫ θ in Θ_star, E.v θ l ∂E.G := by
      intro l
      have h_fn : (fun θ => E.v θ l * ω₀ θ) = Θ_star.indicator (fun θ => E.v θ l) := by
        ext θ; by_cases h : θ ∈ Θ_star <;> simp [ω₀, h]
      rw [h_fn, setIntegral_indicator hΘ_star_meas, inter_eq_self_of_subset_right hΘ_star_sub]
    have h_pstar_of_tail : ∀ a b : ℝ, a ≤ b →
        ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in tailSet a b, E.u θ ∂E.G →
        (∀ l ∈ acc, 0 ≤ ∫ θ in tailSet a b, E.v θ l ∂E.G) →
        E.SolvesPStar (tailSet a b) := by
      intro a b _ hu_le h_acc_sub
      let T := tailSet a b
      have hT_meas : MeasurableSet T := measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)
      have hT_sub : T ⊆ stateSpace := inter_subset_left
      have hu_T_pos : 0 < ∫ θ in T, E.u θ ∂E.G := hu_pos.trans_le hu_le
      have hT_feas : E.PStarFeasible T := by
        refine ⟨hT_meas, hT_sub, fun _ => ?_⟩
        have hu_int : IntegrableOn E.u stateSpace E.G := integrableOn_stateSpace_of_bounded hE.u_meas hE.u_bdd
        have h_split_Θ : ∫ θ in stateSpace, E.u θ ∂E.G =
            ∫ θ in Θ_star, E.u θ ∂E.G + ∫ θ in stateSpace \ Θ_star, E.u θ ∂E.G := by
          rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_stateSpace.diff hΘ_star_meas)
            (hu_int.mono_set hΘ_star_sub) (hu_int.mono_set diff_subset), union_diff_cancel hΘ_star_sub]
        have h_split_T : ∫ θ in stateSpace, E.u θ ∂E.G =
            ∫ θ in T, E.u θ ∂E.G + ∫ θ in stateSpace \ T, E.u θ ∂E.G := by
          rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_stateSpace.diff hT_meas)
            (hu_int.mono_set hT_sub) (hu_int.mono_set diff_subset), union_diff_cancel hT_sub]
        linarith
      have h_acc_le : E.F.real acc ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in T, E.v θ l ∂E.G} :=
        measureReal_mono (fun l hl => ⟨hl.1, h_acc_sub l hl⟩) (measure_ne_top E.F _)
      have hJ_le : E.J Θ_star ≤ E.J T := by
        dsimp only [Env.J]
        exact mul_le_mul hu_le h_acc_le measureReal_nonneg hu_T_pos.le
      exact ⟨hT_feas, fun Θ₁' hΘ₁' => (hΘ_star_max Θ₁' hΘ₁').trans hJ_le⟩
    rcases acc_min_or_antitone_cofinal hacc_ne with ⟨l₀, hl₀_acc, hl₀_min⟩ | ⟨lseq, hlseq_acc, hlseq_anti, hlseq_cofinal⟩
    · obtain ⟨a, b, _, _, hab, hu_le, hv_nn⟩ := convex_dominates_single E hE hu hneg hl₀_acc.1
        (hconv l₀ hl₀_acc.1) hω₀ (hω₀_u_eq.symm ▸ hu_pos) (hω₀_v_eq l₀ ▸ hl₀_acc.2)
      rw [hω₀_u_eq] at hu_le
      have h_acc_sub : ∀ l ∈ acc, 0 ≤ ∫ θ in tailSet a b, E.v θ l ∂E.G := by
        intro l hl
        refine le_trans hv_nn (setIntegral_mono_on ?_ ?_ (measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)) fun θ hθ => ?_)
        · obtain ⟨C_v, hCv⟩ := hE.v_bdd
          exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ l₀ hl₀_acc.1⟩ |>.mono_set inter_subset_left
        · obtain ⟨C_v, hCv⟩ := hE.v_bdd
          exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ l hl.1⟩ |>.mono_set inter_subset_left
        · exact (hE.v_strictMono θ hθ.1).monotoneOn hl₀_acc.1 hl.1 (hl₀_min l hl)
      exact ⟨tailSet a b, h_pstar_of_tail a b hab hu_le h_acc_sub, Or.inr ⟨b, a, hab, rfl⟩⟩
    · let K : Set (ℝ × ℝ) := (Icc (-2 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 1) ∩ {p | p.1 ≤ p.2}
      have hK_closed : IsClosed K :=
        (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
      have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed inter_subset_left
      have h_step : ∀ n : ℕ, ∃ p : ℝ × ℝ, p ∈ K ∧
          ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in tailSet p.1 p.2, E.u θ ∂E.G ∧
          0 ≤ ∫ θ in tailSet p.1 p.2, E.v θ (lseq n) ∂E.G := by
        intro n
        obtain ⟨a, b, ha, hb, hab, hu_le, hv_nn⟩ := convex_dominates_single E hE hu hneg (hlseq_acc n).1
          (hconv (lseq n) (hlseq_acc n).1) hω₀ (hω₀_u_eq.symm ▸ hu_pos) (hω₀_v_eq (lseq n) ▸ (hlseq_acc n).2)
        rw [hω₀_u_eq] at hu_le
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, hu_le, hv_nn⟩
      choose p hp_mem hp_u hp_v using h_step
      obtain ⟨⟨a_star, b_star⟩, ⟨_, ha_le_b⟩, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hp_mem
      have ha_lim : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 a_star) := continuous_fst.continuousAt.tendsto.comp hφ_lim
      have hb_lim : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 b_star) := continuous_snd.continuousAt.tendsto.comp hφ_lim
      have hu_lim := tendsto_setIntegral_tailSet E hE hE.u_meas hE.u_bdd ha_lim hb_lim
      have hu_le : ∫ θ in Θ_star, E.u θ ∂E.G ≤ ∫ θ in tailSet a_star b_star, E.u θ ∂E.G :=
        ge_of_tendsto hu_lim (Filter.Eventually.of_forall fun n => hp_u (φ n))
      have h_acc_sub : ∀ l ∈ acc, 0 ≤ ∫ θ in tailSet a_star b_star, E.v θ l ∂E.G := by
        intro l hl
        obtain ⟨N, hN⟩ := hlseq_cofinal l hl
        obtain ⟨C_v, hCv⟩ := hE.v_bdd
        have hv_meas : Measurable (fun θ => E.v θ l) := hE.v_meas.comp (measurable_id.prodMk measurable_const)
        have hv_bdd : ∃ C, ∀ θ ∈ stateSpace, |E.v θ l| ≤ C := ⟨C_v, fun θ hθ => hCv θ hθ l hl.1⟩
        have hv_lim := tendsto_setIntegral_tailSet E hE hv_meas hv_bdd ha_lim hb_lim
        refine ge_of_tendsto hv_lim (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hl_le : lseq (φ n) ≤ l := (hlseq_anti (hn.trans (hφ_mono.id_le n))).trans hN
        have hv_n := hp_v (φ n)
        refine hv_n.trans (setIntegral_mono_on ?_ ?_ (measurableSet_stateSpace.inter (measurableSet_Iic.union measurableSet_Ici)) fun θ hθ => ?_)
        · exact integrableOn_stateSpace_of_bounded (hE.v_meas.comp (measurable_id.prodMk measurable_const))
            ⟨C_v, fun θ hθ => hCv θ hθ (lseq (φ n)) (hlseq_acc (φ n)).1⟩ |>.mono_set inter_subset_left
        · exact integrableOn_stateSpace_of_bounded hv_meas hv_bdd |>.mono_set inter_subset_left
        · exact (hE.v_strictMono θ hθ.1).monotoneOn (hlseq_acc (φ n)).1 hl.1 hl_le
      exact ⟨tailSet a_star b_star, h_pstar_of_tail a_star b_star ha_le_b hu_le h_acc_sub, Or.inr ⟨b_star, a_star, ha_le_b, rfl⟩⟩

end

theorem solution (E : Env) (hE : E.Standing) (hu : E.UIsState) (hneg : E.NegativelyAligned) :
    ((∀ l ∈ E.Λ, ConcaveOn ℝ stateSpace (fun θ => E.v θ l)) →
      ∃ Θ₁, E.SolvesPStar Θ₁ ∧
        (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θs < θss ∧ θs ≤ 0 ∧ 0 ≤ θss ∧ Θ₁ = intervalSet θs θss)) ∧
    ((∀ l ∈ E.Λ, ConvexOn ℝ stateSpace (fun θ => E.v θ l)) →
      ∃ Θ₁, E.SolvesPStar Θ₁ ∧
        (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θss ≤ θs ∧ Θ₁ = tailSet θss θs)) :=
  ⟨fun hconc => theorem_4_concave E hE hu hneg hconc,
   fun hconv => theorem_4_convex E hE hu hneg hconv⟩
