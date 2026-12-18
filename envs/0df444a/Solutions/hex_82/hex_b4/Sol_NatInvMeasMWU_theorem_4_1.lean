-- Prove2me | solution 1 for NatInvMeasMWU.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:17:40.776744+00:00
-- url     : https://prove2.me/submissions/e0bda672-5352-4174-b555-828ec7558224

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace T41Aux

/-- A cluster point of a sequence, evaluated by a continuous function along which the
sequence converges, gives the limit. -/
theorem eq_of_mapClusterPt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    {u : ℕ → α} {a : α} (ha : MapClusterPt a atTop u) {φ : α → β} (hφ : Continuous φ) {c : β}
    (hc : Tendsto (φ ∘ u) atTop (𝓝 c)) : φ a = c := by
  have h1 : MapClusterPt (φ a) atTop (φ ∘ u) := ha.tendsto_comp (hφ.tendsto a)
  exact eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ hc))

end T41Aux

open T41Aux NatInvMeasMWU

theorem solution {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → X) (hf : Continuous f) (O : X → ℝ) (hO : Continuous O) (x : X)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (y : ℝ)
    (hy : Tendsto (fun i : ℕ => timeAvg f O (N i) x) atTop (𝓝 y)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ (omegaLim f x) = 1 ∧
      ∫ z, O z ∂μ = y ∧ MeasurePreserving f μ μ := by
  -- empirical measures
  let em : ℕ → Measure X := fun n =>
    ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (f^[k] x)
  have hem_prob : ∀ n, IsProbabilityMeasure (em n) := by
    intro n
    constructor
    simp only [em, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  let emp : ℕ → ProbabilityMeasure X := fun n => ⟨em n, hem_prob n⟩
  have hint : ∀ (g : X →ᵇ ℝ) (n : ℕ), ∫ z, g z ∂(emp n : Measure X)
      = ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (f^[k] x) := by
    intro g n
    change ∫ z, g z ∂(em n) = _
    simp only [em]
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp only [integral_dirac, smul_eq_mul]
      congr 1
      rw [ENNReal.toReal_inv]
      congr 1
    · intro k _
      exact (g.integrable _)
  -- the sequence along `N i - 1`
  let u : ℕ → ProbabilityMeasure X := fun i => emp (N i - 1)
  have hint' : ∀ g : X →ᵇ ℝ, ∀ᶠ i in atTop, ∫ z, g z ∂(u i : Measure X)
      = (N i : ℝ)⁻¹ * ∑ k ∈ Finset.range (N i), g (f^[k] x) := by
    intro g
    filter_upwards [hN.eventually_ge_atTop 1] with i hi
    rw [hint]
    have : N i - 1 + 1 = N i := Nat.sub_add_cancel hi
    rw [this]
    congr 2
    have h' : ((N i - 1 : ℕ) : ℝ) + 1 = (N i : ℝ) := by
      exact_mod_cast this
    rw [h']
  obtain ⟨μ, -, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure X)).exists_clusterPt
    (f := map u atTop) (le_principal_iff.2 univ_mem)
  have hμc : MapClusterPt μ atTop u := hμ
  -- key: limits of Cesàro averages along N give integrals against μ
  have key : ∀ (g : X →ᵇ ℝ) (c : ℝ),
      Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ k ∈ Finset.range (N i), g (f^[k] x)) atTop (𝓝 c) →
      ∫ z, g z ∂(μ : Measure X) = c := by
    intro g c hc
    refine eq_of_mapClusterPt hμc
      (φ := fun ν : ProbabilityMeasure X => ∫ z, g z ∂(ν : Measure X))
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g) ?_
    exact hc.congr' (by filter_upwards [hint' g] with i hi; exact hi.symm)
  have key' : ∀ (g : X →ᵇ ℝ) (c : ℝ),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (f^[k] x)) atTop (𝓝 c) →
      ∫ z, g z ∂(μ : Measure X) = c := fun g c hc => key g c (hc.comp hN)
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · -- full mass on the ω-limit set
    set W := omegaLim f x with hW
    have hWc : IsClosed W := isClosed_omegaLimit _ _ _
    have hWne : W.Nonempty := nonempty_omegaLimit _ _ _ (Set.singleton_nonempty x)
    have hdist : Tendsto (fun k => Metric.infDist (f^[k] x) W) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev := eventually_mapsTo_of_isOpen_of_omegaLimit_subset (f := atTop)
        (ϕ := fun n : ℕ => f^[n]) (s := {x}) (Metric.isOpen_thickening (δ := ε) (E := W))
        (Metric.self_subset_thickening hε W)
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev
      refine ⟨M, fun n hn => ?_⟩
      have hm := hM n hn (Set.mem_singleton x)
      rw [Metric.mem_thickening_iff_infDist_lt hWne] at hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      exact hm
    -- approximating functions
    let gfun : ℕ → X → ℝ := fun n z => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist z W)
    have gcont : ∀ n, Continuous (gfun n) := fun n =>
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (Metric.continuous_infDist_pt W)))
    let g : ℕ → X →ᵇ ℝ := fun n => BoundedContinuousFunction.mkOfCompact ⟨gfun n, gcont n⟩
    have g_le : ∀ n z, ‖gfun n z‖ ≤ 1 := by
      intro n z
      have h0 : 0 ≤ ((n : ℝ) + 1) * Metric.infDist z W :=
        mul_nonneg (by positivity) Metric.infDist_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith)
    have hgint : ∀ n, ∫ z, gfun n z ∂(μ : Measure X) = 1 := by
      intro n
      have := key' (g n) 1 ?_
      · exact this
      apply Filter.Tendsto.cesaro
      have : Tendsto (fun k => gfun n (f^[k] x)) atTop
          (𝓝 (max 0 (1 - ((n : ℝ) + 1) * 0))) :=
        (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).tendsto
          0 |>.comp hdist
      simpa [g] using this
    have hlim : Tendsto (fun n => ∫ z, gfun n z ∂(μ : Measure X)) atTop
        (𝓝 (∫ z, W.indicator (fun _ => (1 : ℝ)) z ∂(μ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (gcont n).aestronglyMeasurable) (integrable_const 1)
        (fun n => Eventually.of_forall (g_le n)) (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ W
      · have : Metric.infDist z W = 0 := Metric.infDist_zero_of_mem hz
        simp [gfun, this, hz]
      · have hpos : 0 < Metric.infDist z W := (hWc.notMem_iff_infDist_pos hWne).1 hz
        rw [Set.indicator_of_notMem hz]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist z W)
        filter_upwards [eventually_ge_atTop M] with n hn
        have h1 : (1 : ℝ) / Metric.infDist z W < (n : ℝ) + 1 := by
          have : (M : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h2 : 1 < ((n : ℝ) + 1) * Metric.infDist z W := by
          rwa [div_lt_iff₀ hpos] at h1
        simp only [gfun]
        rw [max_eq_left (by linarith)]
    simp only [hgint] at hlim
    have h1 := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [integral_indicator_const _ hWc.measurableSet, smul_eq_mul, mul_one] at h1
    have h2 : (μ : Measure X).real W = 1 := h1.symm
    rw [measureReal_def] at h2
    have hne : (μ : Measure X) W ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, h2, ENNReal.ofReal_one]
  · -- the integral of O
    have := key (BoundedContinuousFunction.mkOfCompact ⟨O, hO⟩) y (by
      refine hy.congr (fun i => ?_)
      simp [timeAvg])
    simpa using this
  · -- invariance
    refine ⟨hf.measurable, ?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    let h : X →ᵇ ℝ := g.compContinuous ⟨f, hf⟩ - g
    have hh : ∫ z, h z ∂(μ : Measure X) = 0 := by
      apply key' h 0
      have heq : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h (f^[k] x)
          = (n : ℝ)⁻¹ * (g (f^[n] x) - g x) := by
        intro n
        congr 1
        have := Finset.sum_range_sub (fun k => g (f^[k] x)) n
        simp only [Function.iterate_zero, id] at this
        rw [← this]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [h, Function.iterate_succ_apply']
      simp only [heq]
      refine squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹ * (2 * ‖g‖)) (fun n => ?_) ?_
      · rw [norm_mul, norm_inv, Real.norm_natCast]
        gcongr
        calc ‖g (f^[n] x) - g x‖ ≤ ‖g (f^[n] x)‖ + ‖g x‖ := norm_sub_le _ _
          _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
          _ = 2 * ‖g‖ := by ring
      · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * ‖g‖)
    have : ∫ z, h z ∂(μ : Measure X) = ∫ z, g (f z) ∂(μ : Measure X) - ∫ z, g z ∂(μ : Measure X) := by
      simp only [h, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      exact integral_sub ((g.compContinuous ⟨f, hf⟩).integrable _) (g.integrable _)
    linarith
