-- Prove2me | solution 1 for PersuasionStopping.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:21:10.55849+00:00
-- url     : https://prove2.me/submissions/fd102f10-4393-42f0-9f44-0e2e99d36a64

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum
import Theorems.hex_dd.hex_f4.Thm_PersuasionStopping_lemma_7

open MeasureTheory Set Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
open PersuasionStopping
open Classical

/-! ## Section 0: Probability beliefs on `[0, 1]`, step approximations, Giry measurability -/

private def isBel (ν : Measure ℝ) : Prop :=
  ν univ = 1 ∧ ν (Icc 0 1)ᶜ = 0

private lemma isBelief_iff_isBel (ν : Measure ℝ) : IsBelief ν ↔ isBel ν := by
  simp only [IsBelief, isBel, isProbabilityMeasure_iff]

private lemma isBel_measurableSet : MeasurableSet {ν : Measure ℝ | isBel ν} := by
  have hm1 : Measurable (fun ν : Measure ℝ => ν univ) := Measure.measurable_coe MeasurableSet.univ
  have hm2 : Measurable (fun ν : Measure ℝ => ν (Icc (0 : ℝ) 1)ᶜ) :=
    Measure.measurable_coe measurableSet_Icc.compl
  exact (hm1 (measurableSet_singleton 1)).inter (hm2 (measurableSet_singleton 0))

private noncomputable def clamp01 (θ : ℝ) : ℝ := max 0 (min 1 θ)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_mem_Icc (θ : ℝ) : clamp01 θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : clamp01 θ = θ := by
  simp only [clamp01, min_eq_right hθ.2, max_eq_right hθ.1]

private noncomputable def clamp01BCF : ℝ →ᵇ ℝ where
  toContinuousMap := ⟨clamp01, continuous_clamp01⟩
  map_bounded' := ⟨1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := clamp01_mem_Icc x
    have hy := clamp01_mem_Icc y
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩

private noncomputable def mpsTestBCF (m : ℝ) : ℝ →ᵇ ℝ where
  toContinuousMap :=
    ⟨fun θ => max (m - clamp01 θ) 0, (continuous_const.sub continuous_clamp01).max continuous_const⟩
  map_bounded' := ⟨|m| + 1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := clamp01_mem_Icc x
    have hy := clamp01_mem_Icc y
    have hbx : 0 ≤ max (m - clamp01 x) 0 ∧ max (m - clamp01 x) 0 ≤ |m| + 1 := by
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      linarith [le_abs_self m, hx.1]
    have hby : 0 ≤ max (m - clamp01 y) 0 ∧ max (m - clamp01 y) 0 ≤ |m| + 1 := by
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      linarith [le_abs_self m, hy.1]
    constructor <;> linarith⟩

private lemma meanOf_eq_integral_clamp01 {ν : Measure ℝ} (hν : isBel ν) :
    meanOf ν = ∫ θ, clamp01 θ ∂ν := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
  exact hae.mono fun θ hθ => (clamp01_eq_of_mem hθ).symm

private lemma meanOf_mem_Icc {ν : Measure ℝ} (hν : isBel ν) :
    meanOf ν ∈ Icc (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
  have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
  have hint : Integrable (fun θ : ℝ => θ) ν := by
    refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1 (hae.mono fun θ hθ => ?_)
    rw [Real.norm_of_nonneg hθ.1]; exact hθ.2
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ h => h.1), ?_⟩
  calc ∫ θ, θ ∂ν ≤ ∫ _θ, (1 : ℝ) ∂ν :=
        integral_mono_ae hint (integrable_const 1) (hae.mono fun _ h => h.2)
    _ = 1 := by simp

private def stepSet (N k : ℕ) : Set ℝ :=
  if k = 0 then Icc 0 (1 / ((N : ℝ) + 1))
  else Ioc ((k : ℝ) / ((N : ℝ) + 1)) (((k : ℝ) + 1) / ((N : ℝ) + 1))

private lemma measurableSet_stepSet (N k : ℕ) : MeasurableSet (stepSet N k) := by
  by_cases hk : k = 0 <;> simp [stepSet, hk, measurableSet_Icc, measurableSet_Ioc]

private noncomputable def stepFn (φ : ℝ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (stepSet N k).indicator (fun _ => φ ((k : ℝ) / ((N : ℝ) + 1))) θ

private lemma stepSet_unique {N : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃! k ∈ Finset.range (N + 1), θ ∈ stepSet N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases h0 : θ ≤ 1 / ((N : ℝ) + 1)
  · refine ⟨0, ⟨Finset.mem_range.2 (Nat.succ_pos N), ?_⟩, fun k ⟨_, hk⟩ => ?_⟩
    · simpa [stepSet, hθ.1] using h0
    · by_contra hk0
      simp only [stepSet, if_neg hk0, mem_Ioc] at hk
      have h1 : 1 / ((N : ℝ) + 1) ≤ (k : ℝ) / ((N : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      linarith
  · have hθpos : 1 / ((N : ℝ) + 1) < θ := lt_of_not_ge h0
    let m : ℕ := Nat.ceil (θ * ((N : ℝ) + 1)) - 1
    have hprod_gt : (1 : ℝ) < θ * ((N : ℝ) + 1) := (div_lt_iff₀ hNpos).1 hθpos |>.trans_eq (by ring)
    have hprod_le : θ * ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by nlinarith [hθ.2]
    have hceil_ge2 : 2 ≤ Nat.ceil (θ * ((N : ℝ) + 1)) := by
      by_contra hlt
      have hle1 : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ 1 := Nat.lt_succ_iff.1 (not_le.1 hlt)
      have : θ * ((N : ℝ) + 1) ≤ 1 := (Nat.le_ceil _).trans (by exact_mod_cast hle1)
      linarith
    have hm_pos : m ≠ 0 := by omega
    have hm_lt : m < N + 1 := by
      have hceil_le : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ N + 1 := Nat.ceil_le.2 (by exact_mod_cast hprod_le)
      omega
    have hm_add : (m : ℝ) + 1 = (Nat.ceil (θ * ((N : ℝ) + 1)) : ℝ) := by
      have : m + 1 = Nat.ceil (θ * ((N : ℝ) + 1)) := by omega
      exact_mod_cast this
    have hlt_ceil : (m : ℝ) < θ * ((N : ℝ) + 1) := by
      by_contra hle
      have hle' : θ * ((N : ℝ) + 1) ≤ (m : ℝ) := not_lt.1 hle
      have : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ m := Nat.ceil_le.2 hle'
      omega
    have hle_ceil : θ * ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      rw [hm_add]; exact Nat.le_ceil _
    have hm_mem : θ ∈ stepSet N m := by
      simp only [stepSet, if_neg hm_pos, mem_Ioc]
      exact ⟨(div_lt_iff₀ hNpos).2 hlt_ceil, (le_div_iff₀ hNpos).2 hle_ceil⟩
    refine ⟨m, ⟨Finset.mem_range.2 hm_lt, hm_mem⟩, fun k ⟨_, hk⟩ => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [stepSet, ↓reduceIte, mem_Icc, one_div] at hk
      rw [one_div] at hθpos; linarith
    · simp only [stepSet, if_neg hk0, mem_Ioc] at hk
      have hk_lt : (k : ℝ) < (m : ℝ) + 1 := by
        have h2 : θ ≤ ((m : ℝ) + 1) / ((N : ℝ) + 1) := (le_div_iff₀ hNpos).2 hle_ceil
        exact (div_lt_div_iff_of_pos_right hNpos).1 (hk.1.trans_le h2)
      have hm_lt' : (m : ℝ) < (k : ℝ) + 1 := by
        have h1 : (m : ℝ) / ((N : ℝ) + 1) < θ := (div_lt_iff₀ hNpos).2 hlt_ceil
        exact (div_lt_div_iff_of_pos_right hNpos).1 (h1.trans_le hk.2)
      have hkm1 : k < m + 1 := by exact_mod_cast hk_lt
      have hmk1 : m < k + 1 := by exact_mod_cast hm_lt'
      omega

private lemma stepFn_approx (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ ∈ Icc (0 : ℝ) 1, |stepFn φ N θ - φ θ| ≤ ε := by
  have huc : UniformContinuousOn φ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hφ
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀, fun N hN θ hθ => ?_⟩
  obtain ⟨k, ⟨hk_mem, hk_in⟩, hk_uniq⟩ := stepSet_unique (N := N) hθ
  have hstep_eq : stepFn φ N θ = φ ((k : ℝ) / ((N : ℝ) + 1)) := by
    rw [stepFn, Finset.sum_eq_single k]
    · simp [Set.indicator_of_mem hk_in]
    · intro j hj hjne
      have hj_not : θ ∉ stepSet N j := fun h => hjne (hk_uniq j ⟨hj, h⟩)
      simp [Set.indicator_of_notMem hj_not]
    · intro hk_not; exact absurd hk_mem hk_not
  rw [hstep_eq]
  have hk_range : (k : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by
      have : k < N + 1 := Finset.mem_range.1 hk_mem
      exact_mod_cast this.le
    exact ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).2 hk_le⟩
  have hdist : dist ((k : ℝ) / ((N : ℝ) + 1)) θ < δ := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    have hdiff : |((k : ℝ) / ((N : ℝ) + 1)) - θ| ≤ 1 / ((N : ℝ) + 1) := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [stepSet, ↓reduceIte, mem_Icc, Nat.cast_zero, zero_div, zero_sub,
          abs_neg] at hk_in ⊢
        rw [abs_of_nonneg hk_in.1]; exact hk_in.2
      · simp only [stepSet, if_neg hk0, mem_Ioc] at hk_in
        rw [abs_le]
        constructor
        · have : ((k : ℝ) + 1) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) := by ring
          linarith [hk_in.2]
        · linarith [hk_in.1, show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    rw [Real.dist_eq]
    exact hdiff.trans_lt (h1.trans_lt hN₀)
  exact (hδ_spec _ hk_range θ hθ hdist).le

private lemma integrable_stepFn (φ : ℝ → ℝ) (N : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    Integrable (stepFn φ N) ν := by
  unfold stepFn
  exact integrable_finsetSum _ fun k _ => (integrable_const _).indicator (measurableSet_stepSet N k)

private lemma integral_stepFn (φ : ℝ → ℝ) (N : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    ∫ θ, stepFn φ N θ ∂ν =
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) * ν.real (stepSet N k) := by
  unfold stepFn
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (measurableSet_stepSet N k), setIntegral_const, smul_eq_mul, mul_comm]
  · intro k _
    exact (integrable_const _).indicator (measurableSet_stepSet N k)

private noncomputable def belEval (φ : ℝ → ℝ) (ν : Measure ℝ) : ℝ :=
  if isBel ν then ∫ θ, φ θ ∂ν else 0

private lemma belEval_stepFn_eq (φ : ℝ → ℝ) (N : ℕ) (ν : Measure ℝ) :
    belEval (stepFn φ N) ν =
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
        (if isBel ν then ν.real (stepSet N k) else 0) := by
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    simp only [belEval, if_pos hν, integral_stepFn, Finset.mul_sum]
  · simp [belEval, hν]

private lemma integrable_belEval_stepFn {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Ω → Measure ℝ} (hm : Measurable μ) (φ : ℝ → ℝ) (N : ℕ) :
    Integrable (fun ω => belEval (stepFn φ N) (μ ω)) P := by
  have heq : (fun ω => belEval (stepFn φ N) (μ ω)) = fun ω =>
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
        (if isBel (μ ω) then (μ ω).real (stepSet N k) else 0) :=
    funext fun ω => belEval_stepFn_eq φ N (μ ω)
  rw [heq]
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · exact ((Measurable.ite isBel_measurableSet
      ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
      measurable_const).comp hm).aestronglyMeasurable
  · split_ifs with hbel
    · haveI : IsProbabilityMeasure (μ ω) := ((isBelief_iff_isBel _).2 hbel).1
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    · norm_num

private lemma measurable_belEval {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Measurable (belEval φ) := by
  have hm_approx : ∀ N : ℕ, Measurable (belEval (stepFn φ N)) := by
    intro N
    have heq : belEval (stepFn φ N) = fun ν : Measure ℝ =>
        ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
          (if isBel ν then ν.real (stepSet N k) else 0) :=
      funext (belEval_stepFn_eq φ N)
    rw [heq]
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    exact Measurable.ite isBel_measurableSet
      ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal) measurable_const
  refine measurable_of_tendsto_metrizable hm_approx (tendsto_pi_nhds.2 fun ν => ?_)
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
    have hφ_int : Integrable φ ν := by
      refine Integrable.of_bound hφ.measurable.aestronglyMeasurable B (hae.mono fun θ hθ => ?_)
      exact hB θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := stepFn_approx φ hφ.continuousOn (ε / 2) (by linarith)
    refine ⟨N₀, fun N hN => ?_⟩
    simp only [belEval, if_pos hν, Real.dist_eq]
    have hstep_int : Integrable (stepFn φ N) ν := integrable_stepFn φ N
    have hdiff : |∫ θ, stepFn φ N θ ∂ν - ∫ θ, φ θ ∂ν| ≤ ε / 2 := by
      rw [← integral_sub hstep_int hφ_int]
      calc |∫ θ, (stepFn φ N θ - φ θ) ∂ν|
          ≤ ∫ θ, |stepFn φ N θ - φ θ| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _θ, (ε / 2) ∂ν :=
            integral_mono_ae (hstep_int.sub hφ_int).abs (integrable_const _)
              (hae.mono fun θ hθ => hN₀ N hN θ hθ)
        _ = ε / 2 := by simp
    exact hdiff.trans_lt (by linarith)
  · simp [belEval, hν]

private lemma belEval_bound {φ : ℝ →ᵇ ℝ} {ν : Measure ℝ} : |belEval φ ν| ≤ ‖φ‖ := by
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    simp only [belEval, if_pos hν]
    calc |∫ θ, φ θ ∂ν| ≤ ∫ θ, |φ θ| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, ‖φ‖ ∂ν := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun θ => by
              dsimp only; rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
      _ = ‖φ‖ := by simp
  · simp [belEval, hν, norm_nonneg]

/-! ## Section 1: Martingale / stopping-time / 1D Jensen tools -/

private lemma isCadlagOn_congr_on_T {Tbar : ℝ} {f g : ℝ → ℝ}
    (heq : ∀ t ∈ Icc (0 : ℝ) Tbar, f t = g t) (hg : IsCadlagOn Tbar g) :
    IsCadlagOn Tbar f := by
  · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hmem : Ico t Tbar ∈ 𝓝[Ici t] t := by
        rw [mem_nhdsWithin]
        exact ⟨Iio Tbar, isOpen_Iio, ht.2, fun x hx => ⟨hx.2, hx.1⟩⟩
      have hfg : ∀ᶠ s in 𝓝[Ici t] t, f s = g s :=
        Filter.mem_of_superset hmem fun s hs => heq s ⟨ht.1.trans hs.1, hs.2.le⟩
      rw [ContinuousWithinAt, heq t ⟨ht.1, ht.2.le⟩]
      exact (hg.1 t ht).tendsto.congr' (hfg.mono fun _ h => h.symm)
    · obtain ⟨l, hl⟩ := hg.2 t ht
      refine ⟨l, hl.congr' ?_⟩
      have hmem : Ioo 0 t ∈ 𝓝[<] t := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi 0, isOpen_Ioi, ht.1, fun x hx => ⟨hx.1, hx.2⟩⟩
      exact Filter.mem_of_superset hmem fun s hs => (heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm

private noncomputable def gridPt (Tbar : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ) * Tbar

private lemma gridPt_mono {Tbar : ℝ} (hT : 0 < Tbar) (N : ℕ) : Monotone (gridPt Tbar N) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) (Nat.cast_nonneg N)) hT.le

private lemma gridPt_self (Tbar : ℝ) {N : ℕ} (hN : 0 < N) : gridPt Tbar N N = Tbar := by
  unfold gridPt; rw [div_self (by positivity), one_mul]

private lemma gridPt_mem_T {Tbar : ℝ} (hT : 0 < Tbar) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    gridPt Tbar N k ∈ Icc (0 : ℝ) Tbar := by
  refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) hT.le, ?_⟩
  calc gridPt Tbar N k ≤ gridPt Tbar N N := gridPt_mono hT N hk
    _ = Tbar := gridPt_self Tbar hN

private noncomputable def discStopFun (Tbar : ℝ) (N : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => if x ≤ 0 then 0 else Tbar
  | k + 1 => if x ≤ gridPt Tbar N k then discStopFun Tbar N x k
             else if x ≤ gridPt Tbar N (k + 1) then gridPt Tbar N (k + 1) else Tbar

private lemma discStopFun_zero {Tbar : ℝ} (hT : 0 ≤ Tbar) (N : ℕ) {x : ℝ} (hx : x ≤ 0) (k : ℕ) :
    discStopFun Tbar N x k = 0 := by
  induction k with
  | zero => simp [discStopFun, hx]
  | succ k ih =>
      have hk0 : (0 : ℝ) ≤ gridPt Tbar N k := by dsimp [gridPt]; positivity
      simp [discStopFun, hx.trans hk0, ih]

private lemma discStopFun_mem_grid {Tbar : ℝ} (_hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∀ k ≤ N, ∃ j ≤ N, discStopFun Tbar N x k = gridPt Tbar N j := by
  intro k hk
  induction k with
  | zero =>
      dsimp [discStopFun]
      split_ifs
      · exact ⟨0, hk, by simp [gridPt]⟩
      · exact ⟨N, le_rfl, (gridPt_self Tbar hN).symm⟩
  | succ k ih =>
      dsimp [discStopFun]
      split_ifs with h1 h2
      · exact ih (Nat.le_of_succ_le hk)
      · exact ⟨k + 1, hk, rfl⟩
      · exact ⟨N, le_rfl, (gridPt_self Tbar hN).symm⟩

private lemma discStopFun_spec {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) :
    ∀ k ≤ N, ∀ x, x ≤ gridPt Tbar N k →
      x ≤ discStopFun Tbar N x k ∧ discStopFun Tbar N x k ≤ max 0 x + Tbar / N := by
  intro k hk x hx
  induction k with
  | zero =>
      have hx0 : x ≤ 0 := by simpa [gridPt] using hx
      rw [discStopFun_zero hT.le N hx0 0]
      exact ⟨hx0, by positivity⟩
  | succ k ih =>
      dsimp [discStopFun]
      by_cases hxk : x ≤ gridPt Tbar N k
      · rw [if_pos hxk]
        exact ih (Nat.le_of_succ_le hk) hxk
      · rw [if_neg hxk, if_pos hx]
        have hlt : gridPt Tbar N k < x := not_le.1 hxk
        have hstep : gridPt Tbar N (k + 1) - gridPt Tbar N k = Tbar / N := by
          dsimp [gridPt]
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
          push_cast
          field_simp [hN0]
          ring
        have hnonneg : 0 ≤ x := le_trans (by dsimp [gridPt]; positivity) hlt.le
        refine ⟨hx, ?_⟩
        rw [max_eq_right hnonneg]
        linarith

private lemma discStopFun_ge_of_gt {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (_hN : 0 < N) :
    ∀ k ≤ N, ∀ x, gridPt Tbar N k < x → discStopFun Tbar N x k = Tbar := by
  intro k hk x hx
  induction k with
  | zero =>
      have hx0 : ¬ x ≤ 0 := by
        have h0 : gridPt Tbar N 0 = 0 := by simp [gridPt]
        linarith
      simp [discStopFun, hx0]
  | succ k ih =>
      have hk1 : gridPt Tbar N k < x := lt_of_le_of_lt (gridPt_mono hT N k.le_succ) hx
      simp [discStopFun, hk1.not_ge, hx.not_ge]

private lemma discStopFun_le_iff {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) (t : ℝ)
    (ht0 : 0 ≤ t) (htT : t < Tbar) :
    ∃ j ≤ N, gridPt Tbar N j ≤ t ∧ ∀ x : ℝ, (discStopFun Tbar N x N ≤ t ↔ x ≤ gridPt Tbar N j) := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k => gridPt Tbar N k ≤ t
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _), by simpa [gridPt] using ht0⟩⟩
  let j := S.max' hS_ne
  have hj_mem := Finset.max'_mem S hS_ne
  rw [Finset.mem_filter, Finset.mem_range] at hj_mem
  have hj_le_N : j ≤ N := Nat.lt_succ_iff.1 hj_mem.1
  have hj_le_t : gridPt Tbar N j ≤ t := hj_mem.2
  have hj_max : ∀ k ≤ N, gridPt Tbar N k ≤ t → k ≤ j := fun k hk hkt =>
    Finset.le_max' S k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), hkt⟩)
  refine ⟨j, hj_le_N, hj_le_t, fun x => ?_⟩
  have hj_lt_N : j < N := by
    by_contra hge
    have hjN : j = N := le_antisymm hj_le_N (not_lt.1 hge)
    have hTN : gridPt Tbar N N = Tbar := by simp [gridPt, hN.ne']
    linarith [hjN ▸ hj_le_t]
  have h_gt_t : t < gridPt Tbar N (j + 1) := by
    by_contra hle
    exact Nat.not_succ_le_self j (hj_max (j + 1) hj_lt_N (not_lt.1 hle))
  have h_exact : ∀ k ≤ N, x ≤ gridPt Tbar N k →
      (discStopFun Tbar N x N = discStopFun Tbar N x k) := by
    intro k hk hxk
    have hstep : ∀ m, k ≤ m → m ≤ N → discStopFun Tbar N x m = discStopFun Tbar N x k := by
      intro m hkm hmN
      induction m with
      | zero =>
          have : k = 0 := Nat.le_zero.1 hkm
          subst this; rfl
      | succ m ihm =>
          rcases eq_or_lt_of_le hkm with rfl | hlt
          · rfl
          · have hkm' : k ≤ m := Nat.lt_succ_iff.1 hlt
            have hxm : x ≤ gridPt Tbar N m := hxk.trans (gridPt_mono hT N hkm')
            rw [discStopFun, if_pos hxm, ihm hkm' (Nat.le_of_succ_le hmN)]
    exact hstep N hk le_rfl
  by_cases hxj : x ≤ gridPt Tbar N j
  · refine ⟨fun _ => hxj, fun _ => ?_⟩
    rw [h_exact j hj_le_N hxj]
    have hj_step : ∀ k ≤ j, x ≤ gridPt Tbar N k → discStopFun Tbar N x k ≤ gridPt Tbar N k := by
      intro k hk hxk
      induction k with
      | zero =>
          have hx0 : x ≤ 0 := by simpa [gridPt] using hxk
          rw [discStopFun_zero hT.le N hx0 0]
          dsimp [gridPt]; positivity
      | succ m ihm =>
          by_cases hxm : x ≤ gridPt Tbar N m
          · rw [discStopFun, if_pos hxm]
            exact (ihm (Nat.le_of_succ_le hk) hxm).trans (gridPt_mono hT N m.le_succ)
          · simp [discStopFun, hxm, hxk]
    exact (hj_step j le_rfl hxj).trans hj_le_t
  · refine ⟨fun hle => ?_, fun h => absurd h hxj⟩
    exfalso
    have hgt_j : gridPt Tbar N j < x := not_le.1 hxj
    by_cases hxT : x ≤ Tbar
    · have h_ge_next : ∀ m ≤ N, j + 1 ≤ m → gridPt Tbar N (j + 1) ≤ discStopFun Tbar N x m := by
        intro m hmN hjm
        induction m with
        | zero => omega
        | succ m ihm =>
            dsimp [discStopFun]
            by_cases hxm : x ≤ gridPt Tbar N m
            · rw [if_pos hxm]
              rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hjm) with hlt | heq
              · exact ihm (Nat.le_of_succ_le hmN) hlt
              · exfalso; rw [← heq] at hxm; exact hxj hxm
            · rw [if_neg hxm]
              split_ifs with hxm1
              · exact gridPt_mono hT N hjm
              · exact (gridPt_mem_T hT hN (Nat.le_of_lt_succ (Nat.lt_succ_of_le hj_lt_N))).2
      have hge := h_ge_next N le_rfl (Nat.succ_le_of_lt hj_lt_N)
      linarith
    · have hTN : discStopFun Tbar N x N = Tbar :=
        discStopFun_ge_of_gt hT hN N le_rfl x (by simpa [gridPt, hN.ne'] using not_le.1 hxT)
      linarith

private noncomputable def discStop {Ω : Type} (Tbar : ℝ) (N : ℕ) (τ : Ω → ℝ) (ω : Ω) : ℝ :=
  discStopFun Tbar N (τ ω) N

private lemma discStop_isStopTimeC {Ω : Type} [mΩ : MeasurableSpace Ω]
    (C : ContModel) (hT : 0 < C.Tbar) (N : ℕ) (hN : 0 < N)
    {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {τ : Ω → ℝ} (hτ : C.IsStopTimeC P ℱ τ) :
    C.IsStopTimeC P ℱ (discStop C.Tbar N τ) := by
  refine ⟨Eventually.of_forall fun ω => ?_, fun t => ?_⟩
  · obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
    rw [discStop, hEq]
    exact gridPt_mem_T hT hN hj
  · by_cases ht0 : t < 0
    · have hemp : {ω | discStop C.Tbar N τ ω ≤ t} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
        rw [discStop, hEq]
        exact ht0.trans_le (gridPt_mem_T hT hN hj).1
      rw [hemp]; exact @MeasurableSet.empty _ (ℱ t)
    · have h0t : 0 ≤ t := not_lt.1 ht0
      by_cases htT : t < C.Tbar
      · obtain ⟨j, -, hj_le, hiff⟩ := discStopFun_le_iff hT hN t h0t htT
        have heq : {ω | discStop C.Tbar N τ ω ≤ t} = {ω | τ ω ≤ gridPt C.Tbar N j} := by
          ext ω; exact hiff (τ ω)
        rw [heq]
        exact hℱ.1 _ _ hj_le _ (hτ.2 (gridPt C.Tbar N j))
      · have huniv : {ω | discStop C.Tbar N τ ω ≤ t} = univ := by
          ext ω; simp only [Set.mem_setOf_eq, mem_univ, iff_true]
          obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
          rw [discStop, hEq]
          exact (gridPt_mem_T hT hN hj).2.trans (not_lt.1 htT)
        rw [huniv]; exact @MeasurableSet.univ _ (ℱ t)

private lemma min_stop_isStopTimeC {Ω : Type} [MeasurableSpace Ω]
    (C : ContModel) {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω}
    {τ : Ω → ℝ} (hτ : C.IsStopTimeC P ℱ τ) {t : ℝ} (ht : t ∈ C.T) :
    C.IsStopTimeC P ℱ (fun ω => min (τ ω) t) := by
  refine ⟨hτ.1.mono fun ω hω => ?_, fun s => ?_⟩
  · rcases le_total (τ ω) t with h | h
    · simpa [min_eq_left h] using hω
    · simpa [min_eq_right h] using ht
  · by_cases hts : t ≤ s
    · have huniv : {ω | min (τ ω) t ≤ s} = univ := by
        ext ω; simp [min_le_of_right_le hts]
      rw [huniv]; exact @MeasurableSet.univ _ (ℱ s)
    · have hst : s < t := not_le.1 hts
      have heq : {ω | min (τ ω) t ≤ s} = {ω | τ ω ≤ s} := by
        ext ω; simp only [Set.mem_setOf_eq, min_le_iff]
        exact ⟨fun h => h.resolve_right (not_le.2 hst), Or.inl⟩
      rw [heq]; exact hτ.2 s

private lemma max_const_isStopTimeC {Ω : Type} [MeasurableSpace Ω]
    (C : ContModel) {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω}
    {σ : Ω → ℝ} (hσ : C.IsStopTimeC P ℱ σ) {t : ℝ} (ht : t ∈ C.T) :
    C.IsStopTimeC P ℱ (fun ω => max t (σ ω)) := by
  refine ⟨hσ.1.mono fun ω hω => ?_, fun s => ?_⟩
  · rcases le_total t (σ ω) with h | h
    · simpa [max_eq_right h] using hω
    · simpa [max_eq_left h] using ht
  · by_cases hts : t ≤ s
    · have heq : {ω | max t (σ ω) ≤ s} = {ω | σ ω ≤ s} := by
        ext ω; simp [hts]
      rw [heq]; exact hσ.2 s
    · have hemp : {ω | max t (σ ω) ≤ s} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.1 hts) (le_max_left _ _)
      rw [hemp]; exact @MeasurableSet.empty _ (ℱ s)

private lemma real_optStop_seq {Ω : Type} [mΩ : MeasurableSpace Ω]
    (C : ContModel) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {X : ℝ → Ω → ℝ}
    (hmeas_int : ∀ t ∈ C.T, Measurable[ℱ t] (X t) ∧ Integrable (X t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar → P[X t | ℱ s] =ᵐ[P] X s)
    (N : ℕ) (pts : ℕ → ℝ) (hpts_mono : ∀ k, k < N → pts k ≤ pts (k + 1))
    (hpts_mem : ∀ k ≤ N, pts k ∈ C.T)
    {σ : Ω → ℝ} (hσ_stop : C.IsStopTimeC P ℱ σ)
    (hσ_range : ∀ ω, ∃ k ≤ N, σ ω = pts k)
    (hσ_ge : ∀ ω, pts 0 ≤ σ ω)
    {B : Set Ω} (hB : MeasurableSet[ℱ (pts 0)] B) :
    ∫ ω in B, X (σ ω) ω ∂P = ∫ ω in B, X (pts 0) ω ∂P := by
  classical
  have hpts_le : ∀ j k, j ≤ k → k ≤ N → pts j ≤ pts k := by
    intro j k hjk hkN
    induction hjk with
    | refl => rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hkN)).trans (hpts_mono m (Nat.lt_of_succ_le hkN))
  have hσ_meas : Measurable σ := measurable_of_Iic fun t => hℱ.2 t _ (hσ_stop.2 t)
  let firstIdx : Ω → ℕ := fun ω => Nat.find (hσ_range ω)
  have hfirst_le : ∀ ω, firstIdx ω ≤ N := fun ω => (Nat.find_spec (hσ_range ω)).1
  have hfirst_eq : ∀ ω, σ ω = pts (firstIdx ω) := fun ω => (Nat.find_spec (hσ_range ω)).2
  have hfirst_meas : ∀ j : ℕ, MeasurableSet {ω | firstIdx ω = j} := by
    intro j
    have heq : {ω | firstIdx ω = j} =
        ({ω | σ ω = pts j} ∩ {ω | j ≤ N}) \ ⋃ i < j, {ω | σ ω = pts i} := by
      ext ω
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion,
        exists_prop, not_exists, not_and]
      constructor
      · intro hj
        subst hj
        refine ⟨⟨hfirst_eq ω, hfirst_le ω⟩, fun i hi hσi => ?_⟩
        exact absurd (Nat.find_min (hσ_range ω) hi) (not_not.2 ⟨hi.le.trans (hfirst_le ω), hσi⟩)
      · rintro ⟨⟨hσj, hjN⟩, hmin⟩
        exact le_antisymm (Nat.find_min' (hσ_range ω) ⟨hjN, hσj⟩)
          (le_of_not_gt fun hlt => hmin _ hlt (hfirst_eq ω))
    rw [heq]
    refine ((hσ_meas (measurableSet_singleton _)).inter (MeasurableSet.const _)).diff ?_
    exact MeasurableSet.biUnion (Set.finite_lt_nat j).countable fun i _ => hσ_meas (measurableSet_singleton _)
  have hint_min : ∀ k ≤ N, Integrable (fun ω => X (min (σ ω) (pts k)) ω) P := by
    intro k hk
    have hsum_eq : (fun ω => X (min (σ ω) (pts k)) ω) =
        fun ω => ∑ j ∈ Finset.range (N + 1),
          ({ω | firstIdx ω = j}).indicator (fun ω' => X (min (pts j) (pts k)) ω') ω := by
      ext ω
      have hidx_mem : firstIdx ω ∈ Finset.range (N + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hfirst_le ω))
      rw [Finset.sum_eq_single (firstIdx ω)]
      · simp [Set.indicator_of_mem, hfirst_eq ω]
      · intro j _ hjne; simp [Set.indicator_of_notMem, Ne.symm hjne]
      · intro hnot; exact absurd hidx_mem hnot
    rw [hsum_eq]
    refine integrable_finsetSum _ fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmin_mem : min (pts j) (pts k) ∈ C.T := by
      rcases le_total (pts j) (pts k) with h | h
      · rw [min_eq_left h]; exact hpts_mem j hjN
      · rw [min_eq_right h]; exact hpts_mem k hk
    exact (hmeas_int _ hmin_mem).2.indicator (hfirst_meas j)
  have hstep : ∀ m ≤ N, ∫ ω in B, X (min (σ ω) (pts m)) ω ∂P = ∫ ω in B, X (pts 0) ω ∂P := by
    intro m hm
    induction m with
    | zero => congr 1; ext ω; rw [min_eq_right (hσ_ge ω)]
    | succ m ih =>
        have hmN : m ≤ N := Nat.le_of_succ_le hm
        have hstep_eq : ∫ ω in B, X (min (σ ω) (pts (m + 1))) ω ∂P =
            ∫ ω in B, X (min (σ ω) (pts m)) ω ∂P := by
          let A_le : Set Ω := {ω | σ ω ≤ pts m}
          let A_gt : Set Ω := {ω | pts m < σ ω}
          have hA_le_meas : MeasurableSet[ℱ (pts m)] A_le := hσ_stop.2 (pts m)
          have hA_gt_meas : MeasurableSet[ℱ (pts m)] A_gt := by
            convert hA_le_meas.compl using 1; ext ω; simp [A_le, A_gt]
          have hB_m : MeasurableSet[ℱ (pts m)] B :=
            hℱ.1 (pts 0) (pts m) (hpts_le 0 m (Nat.zero_le m) hmN) B hB
          have hBA_le : MeasurableSet (B ∩ A_le) := hℱ.2 _ _ (hB_m.inter hA_le_meas)
          have hBA_gt : MeasurableSet (B ∩ A_gt) := hℱ.2 _ _ (hB_m.inter hA_gt_meas)
          have hdisj : Disjoint (B ∩ A_le) (B ∩ A_gt) := by
            rw [Set.disjoint_left]
            rintro ω ⟨_, (h1 : σ ω ≤ pts m)⟩ ⟨_, (h2 : pts m < σ ω)⟩
            exact not_le.2 h2 h1
          have hunion : B = (B ∩ A_le) ∪ (B ∩ A_gt) := by
            ext ω; simp only [mem_union, mem_inter_iff, Set.mem_setOf_eq, A_le, A_gt]
            by_cases h : σ ω ≤ pts m <;> simp [h, not_le.1]
          have h_split1 : ∫ ω in B, X (min (σ ω) (pts (m + 1))) ω ∂P =
              (∫ ω in B ∩ A_le, X (min (σ ω) (pts (m + 1))) ω ∂P) +
              (∫ ω in B ∩ A_gt, X (min (σ ω) (pts (m + 1))) ω ∂P) := by
            nth_rw 1 [hunion]
            exact setIntegral_union hdisj hBA_gt (hint_min (m + 1) hm).integrableOn
              (hint_min (m + 1) hm).integrableOn
          have h_split2 : ∫ ω in B, X (min (σ ω) (pts m)) ω ∂P =
              (∫ ω in B ∩ A_le, X (min (σ ω) (pts m)) ω ∂P) +
              (∫ ω in B ∩ A_gt, X (min (σ ω) (pts m)) ω ∂P) := by
            nth_rw 1 [hunion]
            exact setIntegral_union hdisj hBA_gt (hint_min m hmN).integrableOn
              (hint_min m hmN).integrableOn
          have h_le_eq : ∫ ω in B ∩ A_le, X (min (σ ω) (pts (m + 1))) ω ∂P =
              ∫ ω in B ∩ A_le, X (min (σ ω) (pts m)) ω ∂P := by
            refine setIntegral_congr_fun hBA_le fun ω hω => ?_
            have h1 : σ ω ≤ pts m := hω.2
            have h2 : σ ω ≤ pts (m + 1) := h1.trans (hpts_mono m hm)
            rw [min_eq_left h2, min_eq_left h1]
          have h_gt_eq1 : ∫ ω in B ∩ A_gt, X (min (σ ω) (pts (m + 1))) ω ∂P =
              ∫ ω in B ∩ A_gt, X (pts (m + 1)) ω ∂P := by
            refine setIntegral_congr_fun hBA_gt fun ω hω => ?_
            have hgt : pts m < σ ω := hω.2
            obtain ⟨j, hjN, hj⟩ := hσ_range ω
            have hmj : m + 1 ≤ j := by
              by_contra hlt
              have hjm : j ≤ m := Nat.lt_succ_iff.1 (not_le.1 hlt)
              exact not_le.2 hgt (hj ▸ hpts_le j m hjm hmN)
            rw [min_eq_right (hj ▸ hpts_le (m + 1) j hmj hjN)]
          have h_gt_eq2 : ∫ ω in B ∩ A_gt, X (min (σ ω) (pts m)) ω ∂P =
              ∫ ω in B ∩ A_gt, X (pts m) ω ∂P := by
            refine setIntegral_congr_fun hBA_gt fun ω hω => ?_
            rw [min_eq_right hω.2.le]
          have h_mart_eq : ∫ ω in B ∩ A_gt, X (pts (m + 1)) ω ∂P =
              ∫ ω in B ∩ A_gt, X (pts m) ω ∂P := by
            have hce := setIntegral_condExp (hℱ.2 (pts m)) (hmeas_int _ (hpts_mem (m + 1) hm)).2
              (hB_m.inter hA_gt_meas)
            rw [← hce]
            refine setIntegral_congr_ae hBA_gt ?_
            filter_upwards [hmart (pts m) (pts (m + 1)) (hpts_mem m hmN).1 (hpts_mono m hm)
              (hpts_mem (m + 1) hm).2] with ω hω _
            exact hω
          rw [h_split1, h_split2, h_le_eq, h_gt_eq1, h_gt_eq2, h_mart_eq]
        rw [hstep_eq, ih hmN]
  have hN := hstep N le_rfl
  convert hN using 2
  ext ω
  obtain ⟨k, hkN, hk⟩ := hσ_range ω
  rw [min_eq_left (hk ▸ hpts_le k N hkN le_rfl)]



private lemma real_limit_from_seq {Ω : Type} [mΩ : MeasurableSpace Ω]
    (C : ContModel) (hT : 0 < C.Tbar) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {X : ℝ → Ω → ℝ} (K : ℝ)
    (hmeas_int : ∀ t ∈ C.T, Measurable[ℱ t] (X t) ∧ Integrable (X t) P)
    (hcad : ∀ᵐ ω ∂P, IsCadlagOn C.Tbar (fun t => X t ω))
    (hbdd : ∀ᵐ ω ∂P, ∀ t ∈ C.T, |X t ω| ≤ K)
    {τ : Ω → ℝ} (hτ : C.IsStopTimeC P ℱ τ) :
    AEStronglyMeasurable (fun ω => X (τ ω) ω) P ∧
      Integrable (fun ω => X (τ ω) ω) P ∧
      (∀ t₀ ∈ C.T, ∀ B, MeasurableSet[ℱ t₀] B → (∀ ω ∈ B, t₀ ≤ τ ω) →
        (∀ N : ℕ, ∫ ω in B, X (max t₀ (discStop C.Tbar (N + 1) τ ω)) ω ∂P =
          ∫ ω in B, X t₀ ω ∂P) →
        ∫ ω in B, X (τ ω) ω ∂P = ∫ ω in B, X t₀ ω ∂P) := by
  classical
  have hdisc_ae : ∀ᵐ ω ∂P, ∀ N : ℕ, τ ω ≤ discStop C.Tbar (N + 1) τ ω ∧
      discStop C.Tbar (N + 1) τ ω ≤ τ ω + C.Tbar / ((N : ℝ) + 1) ∧
      (τ ω = C.Tbar → discStop C.Tbar (N + 1) τ ω = C.Tbar) := by
    filter_upwards [hτ.1] with ω hω N
    have hNpos : 0 < N + 1 := Nat.succ_pos N
    have hgridT : gridPt C.Tbar (N + 1) (N + 1) = C.Tbar := gridPt_self C.Tbar hNpos
    have hspec := discStopFun_spec hT hNpos (N + 1) le_rfl (τ ω) (hgridT.symm ▸ hω.2)
    rw [max_eq_right hω.1] at hspec
    refine ⟨hspec.1, by simpa [discStop, Nat.cast_add, Nat.cast_one] using hspec.2, fun heq => ?_⟩
    have hT_le : discStop C.Tbar (N + 1) τ ω ≤ C.Tbar := by
      obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hNpos (τ ω) (N + 1) le_rfl
      rw [discStop, hEq]
      exact (gridPt_mem_T hT hNpos hj).2
    have hle_disc : τ ω ≤ discStop C.Tbar (N + 1) τ ω := hspec.1
    linarith [hle_disc, hT_le, heq]
  have hdisc_mem : ∀ N ω, discStop C.Tbar (N + 1) τ ω ∈ C.T := fun N ω => by
    obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT (Nat.succ_pos N) (τ ω) (N + 1) le_rfl
    rw [discStop, hEq]; exact gridPt_mem_T hT (Nat.succ_pos N) hj
  have hdisc_asm : ∀ N : ℕ, AEStronglyMeasurable (fun ω => X (discStop C.Tbar (N + 1) τ ω) ω) P := by
    intro N
    have hNpos : 0 < N + 1 := Nat.succ_pos N
    have hm_disc : Measurable (discStop C.Tbar (N + 1) τ) :=
      measurable_of_Iic fun t => hℱ.2 t _ ((discStop_isStopTimeC C hT (N + 1) hNpos hℱ hτ).2 t)
    have hrange : ∀ ω, ∃ k ≤ N + 1, discStop C.Tbar (N + 1) τ ω = gridPt C.Tbar (N + 1) k :=
      fun ω => discStopFun_mem_grid hT hNpos (τ ω) (N + 1) le_rfl
    let idx : Ω → ℕ := fun ω => Nat.find (hrange ω)
    have hidx_le : ∀ ω, idx ω ≤ N + 1 := fun ω => (Nat.find_spec (hrange ω)).1
    have hidx_eq : ∀ ω, discStop C.Tbar (N + 1) τ ω = gridPt C.Tbar (N + 1) (idx ω) :=
      fun ω => (Nat.find_spec (hrange ω)).2
    have hidx_meas : ∀ j : ℕ, MeasurableSet {ω | idx ω = j} := by
      intro j
      have heq : {ω | idx ω = j} =
          ({ω | discStop C.Tbar (N + 1) τ ω = gridPt C.Tbar (N + 1) j} ∩ {ω | j ≤ N + 1}) \
            ⋃ i < j, {ω | discStop C.Tbar (N + 1) τ ω = gridPt C.Tbar (N + 1) i} := by
        ext ω
        simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion,
          exists_prop, not_exists, not_and]
        constructor
        · intro hj
          subst hj
          refine ⟨⟨hidx_eq ω, hidx_le ω⟩, fun i hi hσi => ?_⟩
          exact absurd (Nat.find_min (hrange ω) hi) (not_not.2 ⟨hi.le.trans (hidx_le ω), hσi⟩)
        · rintro ⟨⟨hσj, hjN⟩, hmin⟩
          exact le_antisymm (Nat.find_min' (hrange ω) ⟨hjN, hσj⟩)
            (le_of_not_gt fun hlt => hmin _ hlt (hidx_eq ω))
      rw [heq]
      refine ((hm_disc (measurableSet_singleton _)).inter (MeasurableSet.const _)).diff ?_
      exact MeasurableSet.biUnion (Set.finite_lt_nat j).countable fun i _ =>
        hm_disc (measurableSet_singleton _)
    have hsum : (fun ω => X (discStop C.Tbar (N + 1) τ ω) ω) =
        fun ω => ∑ j ∈ Finset.range (N + 2),
          ({ω | idx ω = j}).indicator (fun ω' => X (gridPt C.Tbar (N + 1) j) ω') ω := by
      ext ω
      have hmem : idx ω ∈ Finset.range (N + 2) := Finset.mem_range.2 (Nat.lt_succ_of_le (hidx_le ω))
      rw [Finset.sum_eq_single (idx ω)]
      · simp [Set.indicator_of_mem, hidx_eq ω]
      · intro j _ hjne; simp [Set.indicator_of_notMem, Ne.symm hjne]
      · intro hnot; exact absurd hmem hnot
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
    have hjN : j ≤ N + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hXm : AEStronglyMeasurable (X (gridPt C.Tbar (N + 1) j)) P :=
      ((hmeas_int _ (gridPt_mem_T hT hNpos hjN)).1.mono (hℱ.2 _) le_rfl).aestronglyMeasurable
    exact hXm.indicator (hidx_meas j)
  have htend_disc : ∀ᵐ ω ∂P,
      Tendsto (fun N => X (discStop C.Tbar (N + 1) τ ω) ω) atTop (𝓝 (X (τ ω) ω)) := by
    filter_upwards [hτ.1, hcad, hdisc_ae] with ω hω hcadω hdiscω
    by_cases htop : τ ω = C.Tbar
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
      dsimp only
      rw [(hdiscω N).2.2 htop, htop]
    · have hτ_ico : τ ω ∈ Ico 0 C.Tbar := ⟨hω.1, lt_of_le_of_ne hω.2 htop⟩
      have hrc := hcadω.1 (τ ω) hτ_ico
      have htend_t : Tendsto (fun N : ℕ => discStop C.Tbar (N + 1) τ ω) atTop (𝓝[Ici (τ ω)] (τ ω)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun N => (hdiscω N).1⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hε hT)
        refine ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hdiscω N).1)]
        have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
        have h2 : C.Tbar / ((N : ℝ) + 1) < ε := by
          calc C.Tbar / ((N : ℝ) + 1) = C.Tbar * (1 / ((N : ℝ) + 1)) := by ring
            _ < C.Tbar * (ε / C.Tbar) := mul_lt_mul_of_pos_left (h1.trans_lt hN₀) hT
            _ = ε := by field_simp [hT.ne']
        linarith [(hdiscω N).2.1]
      exact hrc.tendsto.comp htend_t
  have hτ_asm : AEStronglyMeasurable (fun ω => X (τ ω) ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hdisc_asm htend_disc
  have hτ_int : Integrable (fun ω => X (τ ω) ω) P := by
    refine Integrable.of_bound hτ_asm K ?_
    filter_upwards [hτ.1, hbdd] with ω hω hbddω
    exact hbddω (τ ω) hω
  refine ⟨hτ_asm, hτ_int, fun t₀ ht₀ B hB ht₀_le hseq => ?_⟩
  have hB_meas : MeasurableSet B := hℱ.2 t₀ _ hB
  have hseq_tend : Tendsto (fun N => ∫ ω in B, X (max t₀ (discStop C.Tbar (N + 1) τ ω)) ω ∂P)
      atTop (𝓝 (∫ ω in B, X (τ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max K 0)
      (fun N => (hdisc_asm N).mono_measure Measure.restrict_le_self |>.congr ?_)
      (integrable_const _) ?_ ?_
    · filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hdisc_ae] with ω hωB hdiscω
      have hle : t₀ ≤ discStop C.Tbar (N + 1) τ ω := (ht₀_le ω hωB).trans (hdiscω N).1
      rw [max_eq_right hle]
    · intro N
      refine ae_restrict_of_ae (hbdd.mono fun ω hbddω => ?_)
      have hmem : max t₀ (discStop C.Tbar (N + 1) τ ω) ∈ C.T := by
        rcases le_total t₀ (discStop C.Tbar (N + 1) τ ω) with h | h
        · rw [max_eq_right h]; exact hdisc_mem N ω
        · rw [max_eq_left h]; exact ht₀
      exact (hbddω _ hmem).trans (le_max_left K 0)
    · filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hdisc_ae,
        ae_restrict_of_ae htend_disc] with ω hωB hdiscω htendω
      refine htendω.congr' (Eventually.of_forall fun N => ?_)
      dsimp only
      rw [max_eq_right ((ht₀_le ω hωB).trans (hdiscω N).1)]
  exact tendsto_nhds_unique (hseq_tend.congr fun N => hseq N) tendsto_const_nhds

private lemma realMart_optStop' {Ω : Type} [mΩ : MeasurableSpace Ω]
    (C : ContModel) (hT : 0 < C.Tbar) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {X : ℝ → Ω → ℝ} (K : ℝ)
    (hmeas_int : ∀ t ∈ C.T, Measurable[ℱ t] (X t) ∧ Integrable (X t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar → P[X t | ℱ s] =ᵐ[P] X s)
    (hcad : ∀ᵐ ω ∂P, IsCadlagOn C.Tbar (fun t => X t ω))
    (hbdd : ∀ᵐ ω ∂P, ∀ t ∈ C.T, |X t ω| ≤ K)
    {τ : Ω → ℝ} (hτ : C.IsStopTimeC P ℱ τ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ C.T)
    {B : Set Ω} (hB : MeasurableSet[ℱ t₀] B)
    (ht₀_le : ∀ ω ∈ B, t₀ ≤ τ ω) :
    ∫ ω in B, X (τ ω) ω ∂P = ∫ ω in B, X t₀ ω ∂P := by
  have hlim := real_limit_from_seq C hT hℱ K hmeas_int hcad hbdd hτ
  refine hlim.2.2 t₀ ht₀ B hB ht₀_le fun N => ?_
  let pts : ℕ → ℝ := fun k => max t₀ (gridPt C.Tbar (N + 1) k)
  have hpts0 : pts 0 = t₀ := by simp [pts, gridPt, ht₀.1]
  have hpts_mono : ∀ k, k < N + 1 → pts k ≤ pts (k + 1) := fun k _ =>
    max_le_max_left t₀ (gridPt_mono hT (N + 1) k.le_succ)
  have hpts_mem : ∀ k ≤ N + 1, pts k ∈ C.T := fun k hk => by
    dsimp [pts]
    rcases le_total t₀ (gridPt C.Tbar (N + 1) k) with h | h
    · rw [max_eq_right h]; exact gridPt_mem_T hT (Nat.succ_pos N) hk
    · rw [max_eq_left h]; exact ht₀
  have hσ_stop : C.IsStopTimeC P ℱ (fun ω => max t₀ (discStop C.Tbar (N + 1) τ ω)) :=
    max_const_isStopTimeC C (discStop_isStopTimeC C hT (N + 1) (Nat.succ_pos N) hℱ hτ) ht₀
  have hσ_range : ∀ ω, ∃ k ≤ N + 1, max t₀ (discStop C.Tbar (N + 1) τ ω) = pts k := fun ω => by
    obtain ⟨k, hk, hEq⟩ := discStopFun_mem_grid hT (Nat.succ_pos N) (τ ω) (N + 1) le_rfl
    exact ⟨k, hk, by simp [discStop, pts, hEq]⟩
  have hσ_ge : ∀ ω, pts 0 ≤ max t₀ (discStop C.Tbar (N + 1) τ ω) :=
    fun ω => hpts0.symm ▸ le_max_left _ _
  have hB' : MeasurableSet[ℱ (pts 0)] B := hpts0.symm ▸ hB
  simpa [hpts0] using real_optStop_seq C hℱ hmeas_int hmart (N + 1) pts hpts_mono hpts_mem
    hσ_stop hσ_range hσ_ge hB'

private lemma convexOn_Icc_integral_le {α : Type} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc (0 : ℝ) 1) φ)
    {X : α → ℝ} (hX : ∀ᵐ ω ∂ν, X ω ∈ Icc (0 : ℝ) 1)
    (hXi : Integrable X ν) (hφi : Integrable (fun ω => φ (X ω)) ν) :
    φ (∫ ω, X ω ∂ν) ≤ ∫ ω, φ (X ω) ∂ν := by
  let x₀ : ℝ := ∫ ω, X ω ∂ν
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg_of_ae (hX.mono fun _ h => h.1), ?_⟩
    calc ∫ ω, X ω ∂ν ≤ ∫ _ω, (1 : ℝ) ∂ν :=
          integral_mono_ae hXi (integrable_const 1) (hX.mono fun _ h => h.2)
      _ = 1 := by simp
  by_cases h0 : x₀ = 0
  · have hzero : X =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hX.mono fun _ h => h.1) hXi).1 h0
    have hφeq : (fun ω => φ (X ω)) =ᵐ[ν] fun _ => φ 0 := hzero.mono fun ω hω => by simp [hω]
    change φ x₀ ≤ ∫ ω, φ (X ω) ∂ν
    rw [integral_congr_ae hφeq, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, h0]
  · by_cases h1 : x₀ = 1
    · have hnonneg : ∀ᵐ ω ∂ν, 0 ≤ 1 - X ω := hX.mono fun _ h => sub_nonneg.2 h.2
      have hint1 : Integrable (fun ω => 1 - X ω) ν := (integrable_const 1).sub hXi
      have heq0 : ∫ ω, (1 - X ω) ∂ν = 0 := by
        rw [integral_sub (integrable_const 1) hXi]
        simp [x₀, h1]
      have hzero : (fun ω => 1 - X ω) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint1).1 heq0
      have hone : X =ᵐ[ν] fun _ => (1 : ℝ) := hzero.mono fun ω hω => by
        simp only [Pi.zero_apply] at hω
        linarith
      have hφeq : (fun ω => φ (X ω)) =ᵐ[ν] fun _ => φ 1 := hone.mono fun ω hω => by simp [hω]
      change φ x₀ ≤ ∫ ω, φ (X ω) ∂ν
      rw [integral_congr_ae hφeq, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul, h1]
    · have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 (Ne.symm h0)
      have hx₀_lt1 : x₀ < 1 := lt_of_le_of_ne hx₀_mem.2 h1
      let S : Set ℝ := {s : ℝ | ∃ u ∈ Ico (0 : ℝ) x₀, s = (φ x₀ - φ u) / (x₀ - u)}
      have hS_ne : S.Nonempty := ⟨(φ x₀ - φ 0) / (x₀ - 0), 0, ⟨le_rfl, hx₀_pos⟩, rfl⟩
      have hS_bdd : ∀ v ∈ Ioc x₀ 1, ∀ s ∈ S, s ≤ (φ v - φ x₀) / (v - x₀) := by
        rintro v ⟨hxv, hv1⟩ s ⟨u, ⟨hu0, hux⟩, rfl⟩
        have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hux.le.trans hx₀_mem.2⟩
        have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hx₀_mem.1.trans hxv.le, hv1⟩
        exact hφ.slope_mono_adjacent hu_mem hv_mem hux hxv
      have hS_bddAbove : BddAbove S := ⟨(φ 1 - φ x₀) / (1 - x₀), hS_bdd 1 ⟨hx₀_lt1, le_rfl⟩⟩
      let c : ℝ := sSup S
      have hline : ∀ x ∈ Icc (0 : ℝ) 1, φ x₀ + c * (x - x₀) ≤ φ x := by
        intro x hx
        rcases lt_trichotomy x x₀ with hlt | rfl | hgt
        · have hle_c : (φ x₀ - φ x) / (x₀ - x) ≤ c :=
            le_csSup hS_bddAbove ⟨x, ⟨hx.1, hlt⟩, rfl⟩
          have hpos : 0 < x₀ - x := sub_pos.2 hlt
          have hmul : φ x₀ - φ x ≤ c * (x₀ - x) := (div_le_iff₀ hpos).1 hle_c
          linarith
        · simp
        · have hc_le : c ≤ (φ x - φ x₀) / (x - x₀) := csSup_le hS_ne (hS_bdd x ⟨hgt, hx.2⟩)
          have hpos : 0 < x - x₀ := sub_pos.2 hgt
          have hmul : c * (x - x₀) ≤ φ x - φ x₀ := (le_div_iff₀ hpos).1 hc_le
          linarith
      have hint_line : Integrable (fun ω => φ x₀ + c * (X ω - x₀)) ν :=
        (integrable_const _).add (Integrable.const_mul (hXi.sub (integrable_const _)) c)
      have h_int_line : ∫ ω, (φ x₀ + c * (X ω - x₀)) ∂ν = φ x₀ := by
        have hsum := integral_add (integrable_const (φ x₀)) (Integrable.const_mul (hXi.sub (integrable_const x₀)) c)
        simpa [x₀, integral_const_mul, integral_sub hXi (integrable_const x₀)] using hsum
      calc φ x₀ = ∫ ω, (φ x₀ + c * (X ω - x₀)) ∂ν := h_int_line.symm
        _ ≤ ∫ ω, φ (X ω) ∂ν := integral_mono_ae hint_line hφi (hX.mono fun ω hω => hline _ hω)

/-! ## Section 2: MPS Fubini identity and Direction 1 (`valuePC ≤ valueR1`) -/

private lemma mps_identity {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..m, ν.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂ν := by
  rw [intervalIntegral.integral_of_le hm.1]
  let F : ℝ → ℝ → ℝ := fun x θ => if 0 ≤ θ ∧ θ ≤ x then (1 : ℝ) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_fst) |>.measurableSet
    exact measurable_const.ite hS measurable_const
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 m)).prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    dsimp [Function.uncurry, F]
    split_ifs <;> norm_num
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hL : ∫ x in Ioc 0 m, ν.real (Icc 0 x) = ∫ x in Ioc 0 m, ∫ θ, F x θ ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have heq : (fun θ => F x θ) = (Icc (0 : ℝ) x).indicator (fun _ => (1 : ℝ)) := by
      ext θ; simp [F, Set.indicator, mem_Icc]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have hR : ∫ θ, (∫ x in Ioc 0 m, F x θ) ∂ν = ∫ θ, max (m - θ) 0 ∂ν := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν
    refine hae.mono fun θ hθ => ?_
    by_cases hθm : θ < m
    · have hae_x : (fun x => F x θ) =ᵐ[volume.restrict (Ioc 0 m)]
          (Ioc θ m).indicator (fun _ => (1 : ℝ)) := by
        have hnull : (volume.restrict (Ioc 0 m)) {θ} = 0 := by
          rw [← nonpos_iff_eq_zero]
          exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton θ)
        have hne : ∀ᵐ x ∂(volume.restrict (Ioc 0 m)), x ≠ θ := by
          rw [ae_iff]; simpa using hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hneθ
        simp only [F, mem_Ioc] at hx ⊢
        by_cases hlt : θ < x
        · simp [hθ.1, hlt.le, Set.indicator_of_mem (show x ∈ Ioc θ m from ⟨hlt, hx.2⟩)]
        · have hnot : ¬ θ ≤ x := fun h => hlt (lt_of_le_of_ne h hneθ.symm)
          simp [hnot, Set.indicator_of_notMem (show x ∉ Ioc θ m from fun h => hlt h.1)]
      dsimp only
      rw [integral_congr_ae hae_x, integral_indicator measurableSet_Ioc, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply measurableSet_Ioc]
      have hinter : Ioc θ m ∩ Ioc 0 m = Ioc θ m :=
        Set.inter_eq_left.2 fun x hx => ⟨hθ.1.trans_lt hx.1, hx.2⟩
      rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hθm.le),
        max_eq_left (sub_nonneg.2 hθm.le)]
    · have hmθ : m ≤ θ := not_lt.1 hθm
      have hae_zero : (fun x => F x θ) =ᵐ[volume.restrict (Ioc 0 m)] fun _ => (0 : ℝ) := by
        have hnull : (volume.restrict (Ioc 0 m)) {m} = 0 := by
          rw [← nonpos_iff_eq_zero]
          exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton m)
        have hne : ∀ᵐ x ∂(volume.restrict (Ioc 0 m)), x ≠ m := by
          rw [ae_iff]; simpa using hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hnem
        have hxlt : x < m := lt_of_le_of_ne hx.2 hnem
        have hnot : ¬ θ ≤ x := not_le.2 (hxlt.trans_le hmθ)
        simp [F, hnot]
      dsimp only
      rw [integral_congr_ae hae_zero, integral_zero, max_eq_right (sub_nonpos.2 hmθ)]
  rw [hL, hswap, hR]

private lemma lemma_6_part1 (C : ContModel) (hC : C.Standing)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω}
    {μ : ℝ → Ω → Measure ℝ} {τ : Ω → ℝ}
    (hfeas : C.IsFeasibleC P ℱ μ) (hob : C.IsObedientC P ℱ μ τ) :
    let g := P.map (fun ω => (meanOf (μ (τ ω) ω), τ ω))
    C.FeasibleR1 g ∧ C.stopValueVC P μ τ = ∫ p, C.V p.1 p.2 ∂g := by
  classical
  rcases hfeas with ⟨hP, hℱ, hpath_ae, hmeas, hmart, hinit⟩
  rcases hob with ⟨hτ, hτ_max⟩
  let belTest : (ℝ →ᵇ ℝ) → ℝ → Ω → ℝ := fun φ t ω => belEval φ (μ t ω)
  have hbel_prop : ∀ φ : ℝ →ᵇ ℝ,
      (∀ t ∈ C.T, Measurable[ℱ t] (belTest φ t) ∧ Integrable (belTest φ t) P) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar → P[belTest φ t | ℱ s] =ᵐ[P] belTest φ s) ∧
      (∀ᵐ ω ∂P, IsCadlagOn C.Tbar (fun t => belTest φ t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ C.T, |belTest φ t ω| ≤ ‖φ‖) ∧
      (∫ ω, belTest φ 0 ω ∂P = ∫ θ, φ θ ∂C.μ0) := by
    intro φ
    have hm_int : ∀ t ∈ C.T, Measurable[ℱ t] (belTest φ t) ∧ Integrable (belTest φ t) P := by
      intro t ht
      have hm : Measurable[ℱ t] (belTest φ t) := (measurable_belEval φ.continuous).comp (hmeas t ht)
      have hint : Integrable (belTest φ t) P :=
        Integrable.of_bound (hm.mono (hℱ.2 t) le_rfl).aestronglyMeasurable ‖φ‖
          (Eventually.of_forall fun ω => belEval_bound)
      exact ⟨hm, hint⟩
    have hmart_φ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar → P[belTest φ t | ℱ s] =ᵐ[P] belTest φ s := by
      intro s t hs hst ht
      have hsT : s ∈ C.T := ⟨hs, hst.trans ht⟩
      have htT : t ∈ C.T := ⟨hs.trans hst, ht⟩
      refine (ae_eq_condExp_of_forall_setIntegral_eq (hℱ.2 s) (hm_int t htT).2
        (fun A _ _ => (hm_int s hsT).2.integrableOn) (fun A hA _ => ?_)
        (hm_int s hsT).1.aestronglyMeasurable).symm
      have hA_meas : MeasurableSet A := hℱ.2 s _ hA
      have hstep_eq : ∀ N : ℕ, ∫ ω in A, belTest φ t ω ∂P - ∫ ω in A, belTest φ s ω ∂P =
          (∫ ω in A, (belTest φ t ω - belEval (stepFn φ N) (μ t ω)) ∂P) +
          (∫ ω in A, (belEval (stepFn φ N) (μ s ω) - belTest φ s ω) ∂P) := by
        intro N
        have hint_step_t : Integrable (fun ω => belEval (stepFn φ N) (μ t ω)) P :=
          integrable_belEval_stepFn ((hmeas t htT).mono (hℱ.2 t) le_rfl) φ N
        have hint_step_s : Integrable (fun ω => belEval (stepFn φ N) (μ s ω)) P :=
          integrable_belEval_stepFn ((hmeas s hsT).mono (hℱ.2 s) le_rfl) φ N
        have hmart_step : ∫ ω in A, belEval (stepFn φ N) (μ t ω) ∂P =
            ∫ ω in A, belEval (stepFn φ N) (μ s ω) ∂P := by
          have h_ind_eq : ∀ k, ∫ ω in A, (if isBel (μ t ω) then (μ t ω).real (stepSet N k) else 0) ∂P =
              ∫ ω in A, (if isBel (μ s ω) then (μ s ω).real (stepSet N k) else 0) ∂P := by
            intro k
            have hae_t : (fun ω => if isBel (μ t ω) then (μ t ω).real (stepSet N k) else 0) =ᵐ[P]
                fun ω => (μ t ω).real (stepSet N k) :=
              hpath_ae.mono fun ω hω => by simp [(isBelief_iff_isBel _).1 (hω.1 t htT)]
            have hae_s : (fun ω => if isBel (μ s ω) then (μ s ω).real (stepSet N k) else 0) =ᵐ[P]
                fun ω => (μ s ω).real (stepSet N k) :=
              hpath_ae.mono fun ω hω => by simp [(isBelief_iff_isBel _).1 (hω.1 s hsT)]
            rw [setIntegral_congr_ae hA_meas (hae_t.mono fun ω h _ => h),
                setIntegral_congr_ae hA_meas (hae_s.mono fun ω h _ => h)]
            have hint_Bt : Integrable (fun ω => (μ t ω).real (stepSet N k)) P := by
              refine Integrable.of_bound
                ((((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal).comp
                  (hmeas t htT)).mono (hℱ.2 t) le_rfl).aestronglyMeasurable 1 ?_
              exact hpath_ae.mono fun ω hω => by
                haveI := (hω.1 t htT).1
                rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
            have hce := setIntegral_condExp (hℱ.2 s) hint_Bt hA
            rw [← hce]
            refine setIntegral_congr_ae hA_meas ?_
            filter_upwards [hmart (stepSet N k) (measurableSet_stepSet N k) s t hs hst ht] with ω hω _
            exact hω
          have hsum_t : ∫ ω in A, belEval (stepFn φ N) (μ t ω) ∂P =
              ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
                ∫ ω in A, (if isBel (μ t ω) then (μ t ω).real (stepSet N k) else 0) ∂P := by
            have heq : (fun ω => belEval (stepFn φ N) (μ t ω)) = fun ω =>
                ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
                  (if isBel (μ t ω) then (μ t ω).real (stepSet N k) else 0) :=
              funext fun ω => belEval_stepFn_eq φ N (μ t ω)
            rw [heq, integral_finsetSum]
            · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
            · intro k _
              refine Integrable.integrableOn (Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _)
              · exact (((Measurable.ite isBel_measurableSet
                  ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
                  measurable_const).comp (hmeas t htT)).mono (hℱ.2 t) le_rfl).aestronglyMeasurable
              · exact Eventually.of_forall fun ω => by
                  split_ifs with hbel
                  · haveI := ((isBelief_iff_isBel _).2 hbel).1
                    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
                  · norm_num
          have hsum_s : ∫ ω in A, belEval (stepFn φ N) (μ s ω) ∂P =
              ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
                ∫ ω in A, (if isBel (μ s ω) then (μ s ω).real (stepSet N k) else 0) ∂P := by
            have heq : (fun ω => belEval (stepFn φ N) (μ s ω)) = fun ω =>
                ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
                  (if isBel (μ s ω) then (μ s ω).real (stepSet N k) else 0) :=
              funext fun ω => belEval_stepFn_eq φ N (μ s ω)
            rw [heq, integral_finsetSum]
            · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
            · intro k _
              refine Integrable.integrableOn (Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _)
              · exact (((Measurable.ite isBel_measurableSet
                  ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
                  measurable_const).comp (hmeas s hsT)).mono (hℱ.2 s) le_rfl).aestronglyMeasurable
              · exact Eventually.of_forall fun ω => by
                  split_ifs with hbel
                  · haveI := ((isBelief_iff_isBel _).2 hbel).1
                    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
                  · norm_num
          rw [hsum_t, hsum_s]
          refine Finset.sum_congr rfl fun k _ => by rw [h_ind_eq k]
        rw [integral_sub (hm_int t htT).2.integrableOn hint_step_t.integrableOn,
            integral_sub hint_step_s.integrableOn (hm_int s hsT).2.integrableOn, hmart_step]
        ring
      have h_eps : ∀ ε > 0, |∫ ω in A, belTest φ t ω ∂P - ∫ ω in A, belTest φ s ω ∂P| ≤ ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := stepFn_approx φ φ.continuous.continuousOn (ε / 2) (by linarith)
        have hN_spec := hN N le_rfl
        have hbd_r : ∀ r ∈ C.T, ∀ ω, isBel (μ r ω) →
            |belTest φ r ω - belEval (stepFn φ N) (μ r ω)| ≤ ε / 2 := by
          intro r _ ω hbel
          haveI : IsProbabilityMeasure (μ r ω) := ((isBelief_iff_isBel _).2 hbel).1
          have hae : ∀ᵐ θ ∂(μ r ω), θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hbel.2
          simp only [belTest, belEval, if_pos hbel]
          have hφi : Integrable φ (μ r ω) :=
            Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
              (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
          have hsi : Integrable (stepFn φ N) (μ r ω) := integrable_stepFn φ N
          rw [← integral_sub hφi hsi]
          calc |∫ θ, (φ θ - stepFn φ N θ) ∂(μ r ω)|
              ≤ ∫ θ, |φ θ - stepFn φ N θ| ∂(μ r ω) := abs_integral_le_integral_abs
            _ ≤ ∫ _θ, (ε / 2) ∂(μ r ω) :=
                integral_mono_ae (hφi.sub hsi).abs (integrable_const _)
                  (hae.mono fun θ hθ => by dsimp only; rw [abs_sub_comm]; exact hN_spec θ hθ)
            _ = ε / 2 := by simp
        have hint_diff_t : Integrable (fun ω => belTest φ t ω - belEval (stepFn φ N) (μ t ω)) (P.restrict A) :=
          (hm_int t htT).2.integrableOn.sub
            (integrable_belEval_stepFn ((hmeas t htT).mono (hℱ.2 t) le_rfl) φ N).integrableOn
        have hint_diff_s : Integrable (fun ω => belEval (stepFn φ N) (μ s ω) - belTest φ s ω) (P.restrict A) :=
          (integrable_belEval_stepFn ((hmeas s hsT).mono (hℱ.2 s) le_rfl) φ N).integrableOn.sub
            (hm_int s hsT).2.integrableOn
        have hbt : |∫ ω in A, (belTest φ t ω - belEval (stepFn φ N) (μ t ω)) ∂P| ≤ ε / 2 := by
          calc |∫ ω in A, (belTest φ t ω - belEval (stepFn φ N) (μ t ω)) ∂P|
              ≤ ∫ ω in A, |belTest φ t ω - belEval (stepFn φ N) (μ t ω)| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ _ω in A, (ε / 2) ∂P :=
                integral_mono_ae hint_diff_t.abs (integrable_const _)
                  (ae_restrict_of_ae (hpath_ae.mono fun ω hω =>
                    hbd_r t htT ω ((isBelief_iff_isBel _).1 (hω.1 t htT))))
            _ = (ε / 2) * P.real A := by simp [mul_comm]
            _ ≤ ε / 2 := mul_le_of_le_one_right (by linarith) measureReal_le_one
        have hbs : |∫ ω in A, (belEval (stepFn φ N) (μ s ω) - belTest φ s ω) ∂P| ≤ ε / 2 := by
          calc |∫ ω in A, (belEval (stepFn φ N) (μ s ω) - belTest φ s ω) ∂P|
              ≤ ∫ ω in A, |belEval (stepFn φ N) (μ s ω) - belTest φ s ω| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ _ω in A, (ε / 2) ∂P :=
                integral_mono_ae hint_diff_s.abs (integrable_const _)
                  (ae_restrict_of_ae (hpath_ae.mono fun ω hω => by
                    dsimp only; rw [abs_sub_comm]; exact hbd_r s hsT ω ((isBelief_iff_isBel _).1 (hω.1 s hsT))))
            _ = (ε / 2) * P.real A := by simp [mul_comm]
            _ ≤ ε / 2 := mul_le_of_le_one_right (by linarith) measureReal_le_one
        rw [hstep_eq N]
        exact (abs_add_le _ _).trans (by linarith)
      have hzero : |∫ ω in A, belTest φ t ω ∂P - ∫ ω in A, belTest φ s ω ∂P| = 0 :=
        le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h_eps ε hε) (abs_nonneg _)
      exact (sub_eq_zero.1 (abs_eq_zero.1 hzero)).symm
    have hcad_φ : ∀ᵐ ω ∂P, IsCadlagOn C.Tbar (fun t => belTest φ t ω) := by
      filter_upwards [hpath_ae] with ω ⟨hbelω, hcadω⟩
      refine isCadlagOn_congr_on_T (fun t ht => ?_) (hcadω φ)
      simp [belTest, belEval, (isBelief_iff_isBel _).1 (hbelω t ht)]
    have hbdd_φ : ∀ᵐ ω ∂P, ∀ t ∈ C.T, |belTest φ t ω| ≤ ‖φ‖ :=
      Eventually.of_forall fun _ _ _ => belEval_bound
    have hinit_φ : ∫ ω, belTest φ 0 ω ∂P = ∫ θ, φ θ ∂C.μ0 := by
      have h0T : (0 : ℝ) ∈ C.T := ⟨le_rfl, hC.Tbar_pos.le⟩
      haveI := hC.prior_prob
      have hae0 : ∀ᵐ θ ∂C.μ0, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hC.prior_supp
      have hφ_int0 : Integrable φ C.μ0 :=
        Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
          (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
      have h_eps : ∀ ε > 0, |∫ ω, belTest φ 0 ω ∂P - ∫ θ, φ θ ∂C.μ0| ≤ ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := stepFn_approx φ φ.continuous.continuousOn (ε / 2) (by linarith)
        have hN_spec := hN N le_rfl
        have hint_step0 : Integrable (fun ω => belEval (stepFn φ N) (μ 0 ω)) P :=
          integrable_belEval_stepFn ((hmeas 0 h0T).mono (hℱ.2 0) le_rfl) φ N
        have hinit_step : ∫ ω, belEval (stepFn φ N) (μ 0 ω) ∂P = ∫ θ, stepFn φ N θ ∂C.μ0 := by
          have heq : (fun ω => belEval (stepFn φ N) (μ 0 ω)) = fun ω =>
              ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
                (if isBel (μ 0 ω) then (μ 0 ω).real (stepSet N k) else 0) :=
            funext fun ω => belEval_stepFn_eq φ N (μ 0 ω)
          rw [heq, integral_finsetSum]
          · rw [integral_stepFn]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul]
            congr 1
            have hae : (fun ω => if isBel (μ 0 ω) then (μ 0 ω).real (stepSet N k) else 0) =ᵐ[P]
                fun ω => (μ 0 ω).real (stepSet N k) :=
              hpath_ae.mono fun ω hω => by simp [(isBelief_iff_isBel _).1 (hω.1 0 h0T)]
            rw [integral_congr_ae hae, hinit (stepSet N k) (measurableSet_stepSet N k)]
          · intro k _
            exact Integrable.const_mul (Integrable.of_bound
              ((((Measurable.ite isBel_measurableSet
                ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
                measurable_const).comp (hmeas 0 h0T)).mono (hℱ.2 0) le_rfl).aestronglyMeasurable) 1
              (Eventually.of_forall fun ω => by
                dsimp only [Function.comp]
                split_ifs with hbel
                · haveI := ((isBelief_iff_isBel _).2 hbel).1
                  simp only [← measureReal_def]
                  rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
                · norm_num)) _
        have h1 : |∫ ω, (belTest φ 0 ω - belEval (stepFn φ N) (μ 0 ω)) ∂P| ≤ ε / 2 := by
          calc |∫ ω, (belTest φ 0 ω - belEval (stepFn φ N) (μ 0 ω)) ∂P|
              ≤ ∫ ω, |belTest φ 0 ω - belEval (stepFn φ N) (μ 0 ω)| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ _ω, (ε / 2) ∂P := by
                refine integral_mono_ae ((hm_int 0 h0T).2.sub hint_step0).abs (integrable_const _) ?_
                filter_upwards [hpath_ae] with ω hω
                have hbel := (isBelief_iff_isBel _).1 (hω.1 0 h0T)
                haveI := ((isBelief_iff_isBel _).2 hbel).1
                have haeθ : ∀ᵐ θ ∂(μ 0 ω), θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hbel.2
                have hφi : Integrable φ (μ 0 ω) := Integrable.of_bound
                  φ.continuous.measurable.aestronglyMeasurable ‖φ‖
                  (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
                have hsi : Integrable (stepFn φ N) (μ 0 ω) := integrable_stepFn φ N
                simp only [belTest, belEval, if_pos hbel]
                rw [← integral_sub hφi hsi]
                calc |∫ θ, (φ θ - stepFn φ N θ) ∂(μ 0 ω)|
                    ≤ ∫ θ, |φ θ - stepFn φ N θ| ∂(μ 0 ω) := abs_integral_le_integral_abs
                  _ ≤ ∫ _θ, (ε / 2) ∂(μ 0 ω) :=
                      integral_mono_ae (hφi.sub hsi).abs (integrable_const _)
                        (haeθ.mono fun θ hθ => by dsimp only; rw [abs_sub_comm]; exact hN_spec θ hθ)
                  _ = ε / 2 := by simp
            _ = ε / 2 := by simp
        have h2 : |∫ θ, stepFn φ N θ ∂C.μ0 - ∫ θ, φ θ ∂C.μ0| ≤ ε / 2 := by
          have hsi : Integrable (stepFn φ N) C.μ0 := integrable_stepFn φ N
          rw [← integral_sub hsi hφ_int0]
          calc |∫ θ, (stepFn φ N θ - φ θ) ∂C.μ0|
              ≤ ∫ θ, |stepFn φ N θ - φ θ| ∂C.μ0 := abs_integral_le_integral_abs
            _ ≤ ∫ _θ, (ε / 2) ∂C.μ0 :=
                integral_mono_ae (hsi.sub hφ_int0).abs (integrable_const _)
                  (hae0.mono fun θ hθ => hN_spec θ hθ)
            _ = ε / 2 := by simp
        have hsplit : ∫ ω, belTest φ 0 ω ∂P - ∫ θ, φ θ ∂C.μ0 =
            (∫ ω, (belTest φ 0 ω - belEval (stepFn φ N) (μ 0 ω)) ∂P) +
            (∫ θ, stepFn φ N θ ∂C.μ0 - ∫ θ, φ θ ∂C.μ0) := by
          rw [integral_sub (hm_int 0 h0T).2 hint_step0, hinit_step]; ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith)
      have hzero : |∫ ω, belTest φ 0 ω ∂P - ∫ θ, φ θ ∂C.μ0| = 0 :=
        le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h_eps ε hε) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 hzero)
    exact ⟨hm_int, hmart_φ, hcad_φ, hbdd_φ, hinit_φ⟩
  -- Now consider `X_mean := belTest clamp01BCF`
  obtain ⟨hm_int_m, hmart_m, hcad_m, hbdd_m, hinit_m⟩ := hbel_prop clamp01BCF
  have hmean_eq : (fun ω => meanOf (μ (τ ω) ω)) =ᵐ[P] fun ω => belTest clamp01BCF (τ ω) ω := by
    filter_upwards [hpath_ae, hτ.1] with ω hω hτω
    have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ ω) hτω)
    simp only [belTest, belEval, if_pos hbel]
    exact meanOf_eq_integral_clamp01 hbel
  have hlim_m := real_limit_from_seq C hC.Tbar_pos hℱ ‖clamp01BCF‖ hm_int_m hcad_m hbdd_m hτ
  have hmean_asm : AEStronglyMeasurable (fun ω => meanOf (μ (τ ω) ω)) P :=
    hlim_m.1.congr hmean_eq.symm
  have hτ_meas : Measurable τ := measurable_of_Iic fun t => hℱ.2 t _ (hτ.2 t)
  have hmap_aem : AEMeasurable (fun ω => (meanOf (μ (τ ω) ω), τ ω)) P :=
    hmean_asm.aemeasurable.prodMk hτ_meas.aemeasurable
  let g : Measure (ℝ × ℝ) := P.map (fun ω => (meanOf (μ (τ ω) ω), τ ω))
  haveI : IsProbabilityMeasure g := Measure.isProbabilityMeasure_map hmap_aem
  have hg_dm : g C.Dmᶜ = 0 := by
    dsimp only [g, ContModel.Dm, ContModel.T]
    rw [Measure.map_apply_of_aemeasurable hmap_aem (isClosed_Icc.prod isClosed_Icc).measurableSet.compl]
    have hnull : (fun ω => (meanOf (μ (τ ω) ω), τ ω)) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc 0 C.Tbar)ᶜ =ᵐ[P]
        (∅ : Set Ω) := by
      have hae : ∀ᵐ ω ∂P, (meanOf (μ (τ ω) ω), τ ω) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 C.Tbar := by
        filter_upwards [hpath_ae, hτ.1] with ω hω hτω
        have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ ω) hτω)
        exact ⟨meanOf_mem_Icc hbel, hτω⟩
      rw [eventuallyEq_empty]
      exact hae.mono fun ω hω hnot => hnot hω
    rw [measure_congr hnull, measure_empty]
  have h0T : (0 : ℝ) ∈ C.T := ⟨le_rfl, hC.Tbar_pos.le⟩
  have hg_mean : ∫ p, p.1 ∂g = ∫ θ, θ ∂C.μ0 := by
    have hid_int : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1) g := continuous_fst.measurable.aestronglyMeasurable
    rw [integral_map hmap_aem hid_int, integral_congr_ae hmean_eq]
    have hopt0 := realMart_optStop' C hC.Tbar_pos hℱ ‖clamp01BCF‖ hm_int_m hmart_m hcad_m hbdd_m
      (max_const_isStopTimeC C hτ h0T) h0T (@MeasurableSet.univ _ (ℱ 0))
      (fun ω _ => le_max_left 0 (τ ω))
    have h_ae_max : (fun ω => belTest clamp01BCF (max 0 (τ ω)) ω) =ᵐ[P]
        fun ω => belTest clamp01BCF (τ ω) ω :=
      hτ.1.mono fun ω hω => by dsimp only; rw [max_eq_right hω.1]
    have h_int_max : ∫ ω, belTest clamp01BCF (τ ω) ω ∂P =
        ∫ ω in univ, belTest clamp01BCF (max 0 (τ ω)) ω ∂P := by
      rw [setIntegral_univ]; exact (integral_congr_ae h_ae_max).symm
    rw [h_int_max, hopt0, setIntegral_univ, hinit_m]
    haveI := hC.prior_prob
    refine integral_congr_ae ((ae_iff.2 hC.prior_supp).mono fun θ hθ => ?_)
    exact clamp01_eq_of_mem hθ
  -- (OCC)
  have hg_occ : C.OCC g := by
    intro t ht
    have htT : t ∈ C.T := ⟨ht.1, ht.2.le⟩
    let S : Set Ω := {ω | t < τ ω}
    have hS_ℱt : MeasurableSet[ℱ t] S := by
      convert (hτ.2 t).compl using 1; ext ω; simp [S]
    have hS_meas : MeasurableSet S := hℱ.2 t _ hS_ℱt
    have h_pre_S : (fun ω => (meanOf (μ (τ ω) ω), τ ω)) ⁻¹' {p : ℝ × ℝ | t < p.2} = S := rfl
    have hgS_eq : g.real {p : ℝ × ℝ | t < p.2} = P.real S := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hmap_aem (measurableSet_lt measurable_const measurable_snd),
        h_pre_S]
    by_cases hS0 : P S = 0
    · have hgS0 : g {p : ℝ × ℝ | t < p.2} = 0 := by
        rw [Measure.map_apply_of_aemeasurable hmap_aem (measurableSet_lt measurable_const measurable_snd),
          h_pre_S, hS0]
      have hgr0 : g.real {p : ℝ × ℝ | t < p.2} = 0 := by rw [measureReal_def, hgS0, ENNReal.toReal_zero]
      simp only [ContModel.slack, hgr0, zero_mul, sub_zero]
      rw [Measure.restrict_eq_zero.2 hgS0, integral_zero_measure]
    · have hS_pos : 0 < P.real S := by rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top P S)
      have hgS_pos : 0 < g.real {p : ℝ × ℝ | t < p.2} := hgS_eq.symm ▸ hS_pos
      let τ' : Ω → ℝ := fun ω => min (τ ω) t
      have hτ'_stop : C.IsStopTimeC P ℱ τ' := min_stop_isStopTimeC C hτ htT
      have h_tau'_mean_eq : (fun ω => meanOf (μ (τ' ω) ω)) =ᵐ[P] fun ω => belTest clamp01BCF (τ' ω) ω := by
        filter_upwards [hpath_ae, hτ'_stop.1] with ω hω hτω
        have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ' ω) hτω)
        simp only [belTest, belEval, if_pos hbel]
        exact meanOf_eq_integral_clamp01 hbel
      have hlim_τ' := real_limit_from_seq C hC.Tbar_pos hℱ ‖clamp01BCF‖ hm_int_m hcad_m hbdd_m hτ'_stop
      have hmean_τ'_asm : AEStronglyMeasurable (fun ω => meanOf (μ (τ' ω) ω)) P :=
        hlim_τ'.1.congr h_tau'_mean_eq.symm
      have hτ'_meas : Measurable τ' := hτ_meas.min measurable_const
      obtain ⟨KU, hKU⟩ := hC.U_bdd
      have hU_int : Integrable (fun ω => C.U (meanOf (μ (τ ω) ω)) (τ ω)) P := by
        have hmeasU : AEStronglyMeasurable (fun ω => C.U (meanOf (μ (τ ω) ω)) (τ ω)) P :=
          hC.U_meas.comp_aemeasurable hmap_aem |>.aestronglyMeasurable
        refine Integrable.of_bound hmeasU KU ?_
        filter_upwards [hpath_ae, hτ.1] with ω hω hτω
        have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ ω) hτω)
        exact hKU (meanOf (μ (τ ω) ω), τ ω) ⟨meanOf_mem_Icc hbel, hτω⟩
      have hU'_int : Integrable (fun ω => C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) P := by
        have hmeasU' : AEStronglyMeasurable (fun ω => C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) P :=
          hC.U_meas.comp_aemeasurable (hmean_τ'_asm.aemeasurable.prodMk hτ'_meas.aemeasurable) |>.aestronglyMeasurable
        refine Integrable.of_bound hmeasU' KU ?_
        filter_upwards [hpath_ae, hτ'_stop.1] with ω hω hτω
        have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ' ω) hτω)
        exact hKU (meanOf (μ (τ' ω) ω), τ' ω) ⟨meanOf_mem_Icc hbel, hτω⟩
      have h_ob_diff : 0 ≤ ∫ ω in S, (C.U (meanOf (μ (τ ω) ω)) (τ ω) -
          C.U (meanOf (μ t ω)) t) ∂P := by
        have hle := hτ_max τ' hτ'_stop
        dsimp [ContModel.stopValueUC] at hle
        have hdiff_nonneg : 0 ≤ ∫ ω, (C.U (meanOf (μ (τ ω) ω)) (τ ω) -
            C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) ∂P := by
          rw [integral_sub hU_int hU'_int]; linarith
        let Sc : Set Ω := {ω | τ ω ≤ t}
        have hSc_meas : MeasurableSet Sc := hℱ.2 t _ (hτ.2 t)
        have hdisj : Disjoint Sc S := by
          rw [Set.disjoint_left]; rintro ω (h1 : τ ω ≤ t) (h2 : t < τ ω); exact not_le.2 h2 h1
        have hunion : (univ : Set Ω) = Sc ∪ S := by
          ext ω; simp only [mem_univ, mem_union, Set.mem_setOf_eq, Sc, S, true_iff]; exact le_or_gt _ _
        have hsub_int : Integrable (fun ω => C.U (meanOf (μ (τ ω) ω)) (τ ω) -
            C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) P := hU_int.sub hU'_int
        rw [← setIntegral_univ, hunion,
          setIntegral_union hdisj hS_meas hsub_int.integrableOn hsub_int.integrableOn] at hdiff_nonneg
        have hzero_Sc : ∫ ω in Sc, (C.U (meanOf (μ (τ ω) ω)) (τ ω) -
            C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) ∂P = 0 := by
          have hcongr : ∫ ω in Sc, (C.U (meanOf (μ (τ ω) ω)) (τ ω) -
              C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) ∂P = ∫ _ω in Sc, (0 : ℝ) ∂P := by
            refine setIntegral_congr_fun hSc_meas fun ω (hω : τ ω ≤ t) => ?_
            simp [τ', min_eq_left hω]
          rw [hcongr]; simp
        have hS_congr : ∫ ω in S, (C.U (meanOf (μ (τ ω) ω)) (τ ω) -
            C.U (meanOf (μ (τ' ω) ω)) (τ' ω)) ∂P =
            ∫ ω in S, (C.U (meanOf (μ (τ ω) ω)) (τ ω) - C.U (meanOf (μ t ω)) t) ∂P := by
          refine setIntegral_congr_fun hS_meas fun ω (hω : t < τ ω) => ?_
          simp [τ', min_eq_right hω.le]
        linarith
      have hU_t_int : Integrable (fun ω => C.U (meanOf (μ t ω)) t) (P.restrict S) := by
        have h_ae_t : (fun ω => meanOf (μ t ω)) =ᵐ[P] fun ω => belTest clamp01BCF t ω :=
          hpath_ae.mono fun ω hω => by
            have hbel := (isBelief_iff_isBel _).1 (hω.1 t htT)
            simp only [belTest, belEval, if_pos hbel]
            exact meanOf_eq_integral_clamp01 hbel
        have hm_t : AEStronglyMeasurable (fun ω => meanOf (μ t ω)) P :=
          ((hm_int_m t htT).1.mono (hℱ.2 t) le_rfl).aestronglyMeasurable.congr h_ae_t.symm
        have hm_Ut : AEStronglyMeasurable (fun ω => C.U (meanOf (μ t ω)) t) (P.restrict S) :=
          (hC.U_meas.comp_aemeasurable (hm_t.aemeasurable.prodMk aemeasurable_const)).mono_measure
            Measure.restrict_le_self |>.aestronglyMeasurable
        refine Integrable.of_bound hm_Ut KU ?_
        filter_upwards [ae_restrict_of_ae hpath_ae] with ω hω
        have hbel := (isBelief_iff_isBel _).1 (hω.1 t htT)
        exact hKU (meanOf (μ t ω), t) ⟨meanOf_mem_Icc hbel, htT⟩
      have h_opt_S : ∫ ω in S, meanOf (μ (τ ω) ω) ∂P = ∫ ω in S, meanOf (μ t ω) ∂P := by
        have h1 : ∫ ω in S, meanOf (μ (τ ω) ω) ∂P = ∫ ω in S, belTest clamp01BCF (τ ω) ω ∂P :=
          setIntegral_congr_ae hS_meas (hmean_eq.mono fun _ h _ => h)
        have h2 : ∫ ω in S, meanOf (μ t ω) ∂P = ∫ ω in S, belTest clamp01BCF t ω ∂P := by
          refine setIntegral_congr_ae hS_meas (hpath_ae.mono fun ω hω _ => ?_)
          have hbel := (isBelief_iff_isBel _).1 (hω.1 t htT)
          simp only [belTest, belEval, if_pos hbel]
          exact meanOf_eq_integral_clamp01 hbel
        rw [h1, h2]
        exact realMart_optStop' C hC.Tbar_pos hℱ ‖clamp01BCF‖ hm_int_m hmart_m hcad_m hbdd_m hτ
          htT hS_ℱt (fun ω (hω : t < τ ω) => hω.le)
      let PS : Measure Ω := (P S)⁻¹ • P.restrict S
      have hPS_prob : IsProbabilityMeasure PS :=
        ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hS0 (measure_ne_top P S)]⟩
      have h_mhat_eq : (∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | t < p.2} =
          ∫ ω, meanOf (μ t ω) ∂PS := by
        have h_map_int : ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂g = ∫ ω in S, meanOf (μ (τ ω) ω) ∂P := by
          have hmeas_fst : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1) g :=
            continuous_fst.measurable.aestronglyMeasurable
          rw [setIntegral_map (measurableSet_lt measurable_const measurable_snd) hmeas_fst hmap_aem]
          rfl
        rw [h_map_int, h_opt_S, hgS_eq]
        have h_smul : ∫ ω, meanOf (μ t ω) ∂PS = (P.real S)⁻¹ * ∫ ω in S, meanOf (μ t ω) ∂P := by
          dsimp [PS]
          rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
        rw [h_smul, div_eq_mul_inv, mul_comm]
      have h_jensen : C.U ((∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | t < p.2}) t ≤
          (P.real S)⁻¹ * ∫ ω in S, C.U (meanOf (μ t ω)) t ∂P := by
        rw [h_mhat_eq]
        have h_smul_U : ∫ ω, C.U (meanOf (μ t ω)) t ∂PS = (P.real S)⁻¹ * ∫ ω in S, C.U (meanOf (μ t ω)) t ∂P := by
          dsimp [PS]; rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
        rw [← h_smul_U]
        have hX_mem : ∀ᵐ ω ∂PS, meanOf (μ t ω) ∈ Icc (0 : ℝ) 1 := by
          rw [ae_iff, Measure.smul_apply, smul_eq_mul]
          have hnull : (P.restrict S) {ω | ¬ meanOf (μ t ω) ∈ Icc (0 : ℝ) 1} = 0 :=
            ae_iff.1 (ae_restrict_of_ae (hpath_ae.mono fun ω hω =>
              meanOf_mem_Icc ((isBelief_iff_isBel _).1 (hω.1 t htT))))
          rw [hnull, mul_zero]
        have hXi : Integrable (fun ω => meanOf (μ t ω)) PS := by
          have h_ae_t : (fun ω => meanOf (μ t ω)) =ᵐ[P] fun ω => belTest clamp01BCF t ω :=
            hpath_ae.mono fun ω hω => by
              have hbel := (isBelief_iff_isBel _).1 (hω.1 t htT)
              simp only [belTest, belEval, if_pos hbel]
              exact meanOf_eq_integral_clamp01 hbel
          have hm_t : AEStronglyMeasurable (fun ω => meanOf (μ t ω)) P :=
            ((hm_int_m t htT).1.mono (hℱ.2 t) le_rfl).aestronglyMeasurable.congr h_ae_t.symm
          exact (Integrable.of_bound hm_t 1 (hpath_ae.mono fun ω hω => by
            have hm := meanOf_mem_Icc ((isBelief_iff_isBel _).1 (hω.1 t htT))
            rw [Real.norm_of_nonneg hm.1]; exact hm.2)).integrableOn.smul_measure
            (ENNReal.inv_ne_top.2 hS0)
        have hUi : Integrable (fun ω => C.U (meanOf (μ t ω)) t) PS :=
          hU_t_int.smul_measure (ENNReal.inv_ne_top.2 hS0)
        exact convexOn_Icc_integral_le (hC.U_convex t htT) hX_mem hXi hUi
      have h_mul_jensen : g.real {p : ℝ × ℝ | t < p.2} *
          C.U ((∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | t < p.2}) t ≤
          ∫ ω in S, C.U (meanOf (μ t ω)) t ∂P := by
        rw [hgS_eq] at h_jensen ⊢
        have h1 := mul_le_mul_of_nonneg_left h_jensen hS_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at h1
      have h_lhs_eq : ∫ p in {p : ℝ × ℝ | t < p.2}, C.U p.1 p.2 ∂g =
          ∫ ω in S, C.U (meanOf (μ (τ ω) ω)) (τ ω) ∂P := by
        have hmeas_U : AEStronglyMeasurable (fun p : ℝ × ℝ => C.U p.1 p.2) g :=
          hC.U_meas.aestronglyMeasurable
        rw [setIntegral_map (measurableSet_lt measurable_const measurable_snd) hmeas_U hmap_aem]
        rfl
      rw [integral_sub hU_int.integrableOn hU_t_int] at h_ob_diff
      dsimp [ContModel.slack]
      rw [h_lhs_eq]
      linarith
  -- (MPS)
  have hg_mps : C.MPS g := by
    intro m hm
    let g₁ : Measure ℝ := g.map Prod.fst
    haveI : IsProbabilityMeasure g₁ := Measure.isProbabilityMeasure_map continuous_fst.aemeasurable
    have hg₁_supp : g₁ (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply continuous_fst.measurable measurableSet_Icc.compl]
      refine measure_mono_null (fun p hp => ?_) hg_dm
      exact fun h => hp h.1
    have h_g_eq_g₁ : ∀ x : ℝ, g.real (Icc (0 : ℝ) x ×ˢ univ) = g₁.real (Icc (0 : ℝ) x) := by
      intro x
      rw [measureReal_def, measureReal_def, Measure.map_apply continuous_fst.measurable measurableSet_Icc]
      exact congrArg (fun S => (g S).toReal) (by ext p; simp [mem_prod, mem_Icc])
    have h_id_μ0 : ∫ x in (0 : ℝ)..m, C.μ0.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂C.μ0 :=
      @mps_identity C.μ0 hC.prior_prob hC.prior_supp m hm
    have h_id_g₁ : ∫ x in (0 : ℝ)..m, g₁.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂g₁ :=
      mps_identity hg₁_supp hm
    have h_int_swap : ∫ x in (0 : ℝ)..m, (C.μ0.real (Icc 0 x) - g.real (Icc 0 x ×ˢ univ)) =
        ∫ θ, max (m - θ) 0 ∂C.μ0 - ∫ θ, max (m - θ) 0 ∂g₁ := by
      haveI := hC.prior_prob
      have hint1 : IntervalIntegrable (fun x => C.μ0.real (Icc 0 x)) volume 0 m :=
        Monotone.intervalIntegrable fun a b hab =>
          measureReal_mono (Icc_subset_Icc_right hab) (measure_ne_top _ _)
      have hint2 : IntervalIntegrable (fun x => g.real (Icc 0 x ×ˢ univ)) volume 0 m :=
        Monotone.intervalIntegrable fun a b hab =>
          measureReal_mono (Set.prod_mono (Icc_subset_Icc_right hab) Subset.rfl) (measure_ne_top _ _)
      rw [intervalIntegral.integral_sub hint1 hint2, h_id_μ0]
      congr 1
      have heq_fn : (fun x => g.real (Icc 0 x ×ˢ univ)) = fun x => g₁.real (Icc 0 x) :=
        funext h_g_eq_g₁
      rw [heq_fn, h_id_g₁]
    obtain ⟨hm_int_p, hmart_p, hcad_p, hbdd_p, hinit_p⟩ := hbel_prop (mpsTestBCF m)
    have hopt_p := realMart_optStop' C hC.Tbar_pos hℱ ‖mpsTestBCF m‖ hm_int_p hmart_p hcad_p hbdd_p
      (max_const_isStopTimeC C hτ h0T) h0T (@MeasurableSet.univ _ (ℱ 0))
      (fun ω _ => le_max_left 0 (τ ω))
    have h_ae_max_p : (fun ω => belTest (mpsTestBCF m) (max 0 (τ ω)) ω) =ᵐ[P]
        fun ω => belTest (mpsTestBCF m) (τ ω) ω :=
      hτ.1.mono fun ω hω => by dsimp only; rw [max_eq_right hω.1]
    have h_exp_p : ∫ ω, belTest (mpsTestBCF m) (τ ω) ω ∂P = ∫ θ, max (m - θ) 0 ∂C.μ0 := by
      have h_int_max_p : ∫ ω, belTest (mpsTestBCF m) (τ ω) ω ∂P =
          ∫ ω in univ, belTest (mpsTestBCF m) (max 0 (τ ω)) ω ∂P := by
        rw [setIntegral_univ]; exact (integral_congr_ae h_ae_max_p).symm
      rw [h_int_max_p, hopt_p, setIntegral_univ, hinit_p]
      haveI := hC.prior_prob
      refine integral_congr_ae ((ae_iff.2 hC.prior_supp).mono fun θ hθ => ?_)
      simp [mpsTestBCF, clamp01_eq_of_mem hθ]
    have h_g₁_int : ∫ θ, max (m - θ) 0 ∂g₁ = ∫ ω, max (m - meanOf (μ (τ ω) ω)) 0 ∂P := by
      have hmeas_mps : AEStronglyMeasurable (fun θ : ℝ => max (m - θ) 0) g₁ :=
        ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
      have hmeas_mps2 : AEStronglyMeasurable (fun p : ℝ × ℝ => max (m - p.1) 0) g :=
        ((continuous_const.sub continuous_fst).max continuous_const).measurable.aestronglyMeasurable
      change ∫ θ, max (m - θ) 0 ∂(g.map Prod.fst) = _
      rw [integral_map continuous_fst.aemeasurable hmeas_mps,
          integral_map hmap_aem hmeas_mps2]
    have h_jensen_pw : ∀ᵐ ω ∂P, max (m - meanOf (μ (τ ω) ω)) 0 ≤ belTest (mpsTestBCF m) (τ ω) ω := by
      filter_upwards [hpath_ae, hτ.1] with ω hω hτω
      have hbel := (isBelief_iff_isBel _).1 (hω.1 (τ ω) hτω)
      haveI : IsProbabilityMeasure (μ (τ ω) ω) := ((isBelief_iff_isBel _).2 hbel).1
      have haeθ : ∀ᵐ θ ∂(μ (τ ω) ω), θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hbel.2
      simp only [belTest, belEval, if_pos hbel]
      have h_eq_mps : ∫ θ, (mpsTestBCF m) θ ∂(μ (τ ω) ω) = ∫ θ, max (m - θ) 0 ∂(μ (τ ω) ω) := by
        refine integral_congr_ae (haeθ.mono fun θ hθ => ?_)
        simp [mpsTestBCF, clamp01_eq_of_mem hθ]
      rw [h_eq_mps]
      have hcvx : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ => max (m - θ) 0) :=
        ((convexOn_const m (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))).sup
          (convexOn_const 0 (convex_Icc 0 1))
      have hint_θ : Integrable (fun θ : ℝ => θ) (μ (τ ω) ω) := by
        refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
          (haeθ.mono fun θ hθ => by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
      have hint_max : Integrable (fun θ : ℝ => max (m - θ) 0) (μ (τ ω) ω) := by
        refine Integrable.of_bound
          ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
          (|m| + 1) (haeθ.mono fun θ hθ => by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            refine max_le ?_ (by positivity)
            linarith [le_abs_self m, hθ.1])
      exact convexOn_Icc_integral_le hcvx haeθ hint_θ hint_max
    have h_int_lhs : Integrable (fun ω => max (m - meanOf (μ (τ ω) ω)) 0) P := by
      have hm_l : AEStronglyMeasurable (fun ω => max (m - meanOf (μ (τ ω) ω)) 0) P :=
        ((continuous_const.sub continuous_id).max continuous_const).measurable.comp_aemeasurable
          hmean_asm.aemeasurable |>.aestronglyMeasurable
      refine Integrable.of_bound hm_l (|m| + 1) ?_
      filter_upwards [hpath_ae, hτ.1] with ω hω hτω
      have hm_i := meanOf_mem_Icc ((isBelief_iff_isBel _).1 (hω.1 (τ ω) hτω))
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self m, hm_i.1]) (by positivity)
    have h_int_rhs : Integrable (fun ω => belTest (mpsTestBCF m) (τ ω) ω) P :=
      (real_limit_from_seq C hC.Tbar_pos hℱ ‖mpsTestBCF m‖ hm_int_p hcad_p hbdd_p hτ).2.1
    have h_le : ∫ ω, max (m - meanOf (μ (τ ω) ω)) 0 ∂P ≤ ∫ θ, max (m - θ) 0 ∂C.μ0 := by
      calc ∫ ω, max (m - meanOf (μ (τ ω) ω)) 0 ∂P
          ≤ ∫ ω, belTest (mpsTestBCF m) (τ ω) ω ∂P := integral_mono_ae h_int_lhs h_int_rhs h_jensen_pw
        _ = ∫ θ, max (m - θ) 0 ∂C.μ0 := h_exp_p
    dsimp [ContModel.mpsSlack]
    rw [h_int_swap, h_g₁_int]
    linarith
  have hV_eq : C.stopValueVC P μ τ = ∫ p, C.V p.1 p.2 ∂g := by
    dsimp [ContModel.stopValueVC]
    have hmeasV : AEStronglyMeasurable (fun p : ℝ × ℝ => C.V p.1 p.2) g :=
      hC.V_meas.aestronglyMeasurable
    exact (integral_map hmap_aem hmeasV).symm
  exact ⟨⟨⟨inferInstance, hg_dm, hg_mean⟩, hg_occ, hg_mps⟩, hV_eq⟩


/-! ## Section 3: Direction 2 (`FeasibleR1 g → InDeltaMu0B f ∧ meanProj f = g → simple recommendation`) -/

private lemma ae_inSupport_real (μ : Measure ℝ) : ∀ᵐ t ∂μ, InSupport μ t := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hsub : {t : ℝ | ¬ InSupport μ t} ⊆ ⋃ b ∈ {b ∈ B | μ b = 0}, b := by
    intro t ht
    simp only [InSupport, not_forall, not_lt, nonpos_iff_eq_zero] at ht
    rcases ht with ⟨s, hs, hμs⟩
    rcases hB.mem_nhds_iff.mp hs with ⟨b, hbB, htb, hbs⟩
    exact mem_iUnion₂.2 ⟨b, ⟨hbB, measure_mono_null hbs hμs⟩, htb⟩
  have hnull : μ (⋃ b ∈ {b ∈ B | μ b = 0}, b) = 0 := by
    rw [measure_biUnion_null_iff (hBc.mono fun _ h => h.1)]
    exact fun b hb => hb.2
  rw [ae_iff]
  exact measure_mono_null hsub hnull

private lemma contBeliefC_bind_apply {f : Measure (Measure ℝ × ℝ)}
    {S : Set (Measure ℝ × ℝ)} (hS : MeasurableSet S) {B : Set ℝ} (hB : MeasurableSet B) :
    ((f.restrict S).bind Prod.fst) B = ∫⁻ p in S, p.1 B ∂f := by
  rw [Measure.bind_apply hB measurable_fst.aemeasurable]

private lemma contBeliefC_isBelief {C : ContModel} {f : Measure (Measure ℝ × ℝ)}
    (hf : C.InDeltaMu0B f) {s : ℝ} (hpos : 0 < f {p | s < p.2}) :
    IsBelief (contBeliefC f s) := by
  haveI : IsProbabilityMeasure f := hf.1
  let S : Set (Measure ℝ × ℝ) := {p | s < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hS_ne_top : f S ≠ ⊤ := measure_ne_top f S
  have hae : ∀ᵐ p ∂f, isBel p.1 := hf.2.1.mono fun p hp => (isBelief_iff_isBel _).1 hp.1
  rw [isBelief_iff_isBel]
  refine ⟨?_, ?_⟩
  · dsimp [contBeliefC]
    rw [contBeliefC_bind_apply hS MeasurableSet.univ]
    have hl : ∫⁻ p in S, p.1 univ ∂f = ∫⁻ _p in S, (1 : ℝ≥0∞) ∂f :=
      lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun p hp => hp.1))
    rw [hl, setLIntegral_const, one_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hS_ne_top
  · dsimp [contBeliefC]
    rw [contBeliefC_bind_apply hS measurableSet_Icc.compl]
    have hl : ∫⁻ p in S, p.1 (Icc (0 : ℝ) 1)ᶜ ∂f = ∫⁻ _p in S, (0 : ℝ≥0∞) ∂f :=
      lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun p hp => hp.2))
    rw [hl, lintegral_zero, mul_zero]

private lemma contBeliefC_real_apply {C : ContModel} {f : Measure (Measure ℝ × ℝ)}
    (hf : C.InDeltaMu0B f) {S : Set (Measure ℝ × ℝ)} (hS : MeasurableSet S)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((f.restrict S).bind Prod.fst).real B = ∫ p in S, p.1.real B ∂f := by
  haveI : IsProbabilityMeasure f := hf.1
  have hae : ∀ᵐ p ∂f, isBel p.1 := hf.2.1.mono fun p hp => (isBelief_iff_isBel _).1 hp.1
  rw [measureReal_def, contBeliefC_bind_apply hS hB]
  have hmeas : Measurable (fun p : Measure ℝ × ℝ => p.1 B) :=
    (Measure.measurable_coe hB).comp measurable_fst
  have hae_ne : ∀ᵐ p ∂(f.restrict S), p.1 B < ⊤ := by
    refine ae_restrict_of_ae (hae.mono fun p hp => ?_)
    haveI : IsProbabilityMeasure p.1 := ((isBelief_iff_isBel _).2 hp).1
    exact measure_lt_top p.1 B
  have h_eq := integral_toReal hmeas.aemeasurable hae_ne
  simpa [measureReal_def] using h_eq.symm

private lemma contBeliefC_setIntegral_eval {C : ContModel} {f : Measure (Measure ℝ × ℝ)}
    (hf : C.InDeltaMu0B f) {s : ℝ} (hpos : 0 < f {p | s < p.2}) (φ : ℝ →ᵇ ℝ) :
    ∫ θ, φ θ ∂(contBeliefC f s) =
      (f.real {p | s < p.2})⁻¹ * ∫ p in {p | s < p.2}, belEval φ p.1 ∂f := by
  haveI : IsProbabilityMeasure f := hf.1
  let S : Set (Measure ℝ × ℝ) := {p | s < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hbel_s : IsBelief (contBeliefC f s) := contBeliefC_isBelief hf hpos
  haveI : IsProbabilityMeasure (contBeliefC f s) := hbel_s.1
  have hae_f : ∀ᵐ p ∂f, isBel p.1 := hf.2.1.mono fun p hp => (isBelief_iff_isBel _).1 hp.1
  have hae_s : ∀ᵐ θ ∂(contBeliefC f s), θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hbel_s.2
  have h_int_cb : Integrable φ (contBeliefC f s) :=
    Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
  have h_int_f : Integrable (fun p : Measure ℝ × ℝ => belEval φ p.1) (f.restrict S) :=
    (Integrable.of_bound ((measurable_belEval φ.continuous).comp measurable_fst).aestronglyMeasurable
      ‖φ‖ (Eventually.of_forall fun _ => belEval_bound)).integrableOn
  have hstep_eq : ∀ N : ℕ, ∫ θ, stepFn φ N θ ∂(contBeliefC f s) =
      (f.real S)⁻¹ * ∫ p in S, belEval (stepFn φ N) p.1 ∂f := by
    intro N
    rw [integral_stepFn]
    have hcb_real : ∀ k, (contBeliefC f s).real (stepSet N k) =
        (f.real S)⁻¹ * ∫ p in S, p.1.real (stepSet N k) ∂f := by
      intro k
      dsimp [contBeliefC]
      rw [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, contBeliefC_real_apply hf hS (measurableSet_stepSet N k)]
    simp_rw [hcb_real]
    have hsum_f : ∫ p in S, belEval (stepFn φ N) p.1 ∂f =
        ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) * ∫ p in S, p.1.real (stepSet N k) ∂f := by
      have hae_step : (fun p : Measure ℝ × ℝ => belEval (stepFn φ N) p.1) =ᵐ[f.restrict S]
          fun p => ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) * p.1.real (stepSet N k) := by
        refine ae_restrict_of_ae (hae_f.mono fun p hp => ?_)
        haveI := ((isBelief_iff_isBel _).2 hp).1
        dsimp only; rw [belEval_stepFn_eq]; simp [hp]
      have h_int_term : ∀ k ∈ Finset.range (N + 1),
          Integrable (fun p : Measure ℝ × ℝ => φ ((k : ℝ) / ((N : ℝ) + 1)) * p.1.real (stepSet N k))
            (f.restrict S) := fun k _ =>
        Integrable.const_mul (Integrable.of_bound
          (((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal).comp measurable_fst).aestronglyMeasurable
          1 (ae_restrict_of_ae (hae_f.mono fun p hp => by
            haveI := ((isBelief_iff_isBel _).2 hp).1
            dsimp only [Function.comp]
            rw [← measureReal_def, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))) _
      rw [integral_congr_ae hae_step, integral_finsetSum _ h_int_term]
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hsum_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h_eps : ∀ ε > 0, |∫ θ, φ θ ∂(contBeliefC f s) -
      (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := stepFn_approx φ φ.continuous.continuousOn (ε / 2) (by linarith)
    have hN_spec := hN N le_rfl
    have h1 : |∫ θ, φ θ ∂(contBeliefC f s) - ∫ θ, stepFn φ N θ ∂(contBeliefC f s)| ≤ ε / 2 := by
      have hsi : Integrable (stepFn φ N) (contBeliefC f s) := integrable_stepFn φ N
      rw [← integral_sub h_int_cb hsi]
      calc |∫ θ, (φ θ - stepFn φ N θ) ∂(contBeliefC f s)|
          ≤ ∫ θ, |φ θ - stepFn φ N θ| ∂(contBeliefC f s) := abs_integral_le_integral_abs
        _ ≤ ∫ _θ, (ε / 2) ∂(contBeliefC f s) :=
            integral_mono_ae (h_int_cb.sub hsi).abs (integrable_const _)
              (hae_s.mono fun θ hθ => by dsimp only; rw [abs_sub_comm]; exact hN_spec θ hθ)
        _ = ε / 2 := by simp
    have hr_pos : 0 < f.real S := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top f S)
    have h2 : |(f.real S)⁻¹ * ∫ p in S, belEval (stepFn φ N) p.1 ∂f -
        (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f| ≤ ε / 2 := by
      have hint_s : Integrable (fun p : Measure ℝ × ℝ => belEval (stepFn φ N) p.1) (f.restrict S) :=
        (integrable_belEval_stepFn measurable_fst φ N).integrableOn
      rw [← mul_sub, ← integral_sub hint_s h_int_f, abs_mul, abs_of_nonneg (inv_nonneg.2 hr_pos.le)]
      have hsub_bd : |∫ p in S, (belEval (stepFn φ N) p.1 - belEval φ p.1) ∂f| ≤ (ε / 2) * f.real S := by
        calc |∫ p in S, (belEval (stepFn φ N) p.1 - belEval φ p.1) ∂f|
            ≤ ∫ p in S, |belEval (stepFn φ N) p.1 - belEval φ p.1| ∂f := abs_integral_le_integral_abs
          _ ≤ ∫ _p in S, (ε / 2) ∂f := by
              refine integral_mono_ae (hint_s.sub h_int_f).abs (integrable_const _) ?_
              refine ae_restrict_of_ae (hae_f.mono fun p hp => ?_)
              haveI := ((isBelief_iff_isBel _).2 hp).1
              have haeθ : ∀ᵐ θ ∂p.1, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hp.2
              have hφp : Integrable φ p.1 := Integrable.of_bound
                φ.continuous.measurable.aestronglyMeasurable ‖φ‖
                (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
              have hsp : Integrable (stepFn φ N) p.1 := integrable_stepFn φ N
              simp only [belEval, if_pos hp]
              rw [← integral_sub hsp hφp]
              calc |∫ θ, (stepFn φ N θ - φ θ) ∂p.1|
                  ≤ ∫ θ, |stepFn φ N θ - φ θ| ∂p.1 := abs_integral_le_integral_abs
                _ ≤ ∫ _θ, (ε / 2) ∂p.1 :=
                    integral_mono_ae (hsp.sub hφp).abs (integrable_const _) (haeθ.mono fun θ hθ => hN_spec θ hθ)
                _ = ε / 2 := by simp
          _ = (ε / 2) * f.real S := by simp [mul_comm]
      calc (f.real S)⁻¹ * |∫ p in S, (belEval (stepFn φ N) p.1 - belEval φ p.1) ∂f|
          ≤ (f.real S)⁻¹ * ((ε / 2) * f.real S) := mul_le_mul_of_nonneg_left hsub_bd (inv_nonneg.2 hr_pos.le)
        _ = ε / 2 := by field_simp [hr_pos.ne']
    calc |∫ θ, φ θ ∂(contBeliefC f s) - (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f|
        = |(∫ θ, φ θ ∂(contBeliefC f s) - ∫ θ, stepFn φ N θ ∂(contBeliefC f s)) +
            ((f.real S)⁻¹ * ∫ p in S, belEval (stepFn φ N) p.1 ∂f -
              (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f)| := by rw [hstep_eq N]; ring_nf
      _ ≤ |∫ θ, φ θ ∂(contBeliefC f s) - ∫ θ, stepFn φ N θ ∂(contBeliefC f s)| +
            |(f.real S)⁻¹ * ∫ p in S, belEval (stepFn φ N) p.1 ∂f -
              (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring
  have hzero : |∫ θ, φ θ ∂(contBeliefC f s) - (f.real S)⁻¹ * ∫ p in S, belEval φ p.1 ∂f| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h_eps ε hε) (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 hzero)

private lemma tendsto_contBeliefC_right {C : ContModel} {f : Measure (Measure ℝ × ℝ)}
    (hf : C.InDeltaMu0B f) {t₀ : ℝ} (hpos : 0 < f {q | t₀ < q.2}) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ θ, φ θ ∂(contBeliefC f s)) (𝓝[Ici t₀] t₀)
      (𝓝 (∫ θ, φ θ ∂(contBeliefC f t₀))) := by
  haveI : IsProbabilityMeasure f := hf.1
  have hm_tend : Tendsto (fun s => f.real {q : Measure ℝ × ℝ | s < q.2})
      (𝓝[Ici t₀] t₀) (𝓝 (f.real {q : Measure ℝ × ℝ | t₀ < q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : Measure ℝ × ℝ => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[Ici t₀] t₀) (𝓝 (({q : Measure ℝ × ℝ | t₀ < q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (fun s => ∫ q in {q : Measure ℝ × ℝ | s < q.2}, belEval φ q.1 ∂f)
      (𝓝[Ici t₀] t₀) (𝓝 (∫ q in {q : Measure ℝ × ℝ | t₀ < q.2}, belEval φ q.1 ∂f)) := by
    have hF_meas : AEStronglyMeasurable (fun q : Measure ℝ × ℝ => belEval φ q.1) f :=
      ((measurable_belEval φ.continuous).comp measurable_fst).aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : Measure ℝ × ℝ =>
          ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q‖ ≤ ‖φ‖ := by
      refine Eventually.of_forall fun s => Eventually.of_forall fun q => ?_
      by_cases hs : s < q.2
      · rw [Set.indicator_of_mem (show q ∈ {q : Measure ℝ × ℝ | s < q.2} from hs), Real.norm_eq_abs]
        exact belEval_bound
      · simp [hs, norm_nonneg]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q)
        (𝓝[Ici t₀] t₀)
        (𝓝 (({q : Measure ℝ × ℝ | t₀ < q.2}).indicator (fun q => belEval φ q.1) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
      h_ind_meas h_bd (integrable_const _) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : Measure ℝ × ℝ | t₀ < q.2} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  have hcomb : Tendsto (fun s => (f.real {q : Measure ℝ × ℝ | s < q.2})⁻¹ *
      ∫ q in {q : Measure ℝ × ℝ | s < q.2}, belEval φ q.1 ∂f)
      (𝓝[Ici t₀] t₀) (𝓝 ((f.real {q : Measure ℝ × ℝ | t₀ < q.2})⁻¹ *
        ∫ q in {q : Measure ℝ × ℝ | t₀ < q.2}, belEval φ q.1 ∂f)) :=
    (hm_tend.inv₀ hr_pos).mul hb_tend
  rw [contBeliefC_setIntegral_eval hf hpos φ]
  refine hcomb.congr' ?_
  have h_pos_nhd : ∀ᶠ s in 𝓝[Ici t₀] t₀, 0 < f.real {q : Measure ℝ × ℝ | s < q.2} :=
    hm_tend.eventually (Ioi_mem_nhds (by rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)))
  filter_upwards [h_pos_nhd] with s hs
  have hs_pos : 0 < f {q : Measure ℝ × ℝ | s < q.2} := by
    by_contra h0
    have h0' : f {q : Measure ℝ × ℝ | s < q.2} = 0 := le_antisymm (not_lt.1 h0) bot_le
    simp [measureReal_def, h0'] at hs
  exact (contBeliefC_setIntegral_eval hf hs_pos φ).symm

private lemma tendsto_contBeliefC_left {C : ContModel} {f : Measure (Measure ℝ × ℝ)}
    (hf : C.InDeltaMu0B f) {t₀ : ℝ} (hpos : 0 < f {q | t₀ ≤ q.2}) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ θ, φ θ ∂(contBeliefC f s)) (𝓝[<] t₀)
      (𝓝 ((f.real {q : Measure ℝ × ℝ | t₀ ≤ q.2})⁻¹ *
        ∫ q in {q : Measure ℝ × ℝ | t₀ ≤ q.2}, belEval φ q.1 ∂f)) := by
  haveI : IsProbabilityMeasure f := hf.1
  have hm_tend : Tendsto (fun s => f.real {q : Measure ℝ × ℝ | s < q.2})
      (𝓝[<] t₀) (𝓝 (f.real {q : Measure ℝ × ℝ | t₀ ≤ q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : Measure ℝ × ℝ => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[<] t₀) (𝓝 (({q : Measure ℝ × ℝ | t₀ ≤ q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hq, lt_of_lt_of_le (mem_Iio.1 hs) hq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (fun s => ∫ q in {q : Measure ℝ × ℝ | s < q.2}, belEval φ q.1 ∂f)
      (𝓝[<] t₀) (𝓝 (∫ q in {q : Measure ℝ × ℝ | t₀ ≤ q.2}, belEval φ q.1 ∂f)) := by
    have hF_meas : AEStronglyMeasurable (fun q : Measure ℝ × ℝ => belEval φ q.1) f :=
      ((measurable_belEval φ.continuous).comp measurable_fst).aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : Measure ℝ × ℝ =>
          ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q‖ ≤ ‖φ‖ := by
      refine Eventually.of_forall fun s => Eventually.of_forall fun q => ?_
      by_cases hs : s < q.2
      · rw [Set.indicator_of_mem (show q ∈ {q : Measure ℝ × ℝ | s < q.2} from hs), Real.norm_eq_abs]
        exact belEval_bound
      · simp [hs, norm_nonneg]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : Measure ℝ × ℝ | s < q.2}).indicator (fun q => belEval φ q.1) q)
        (𝓝[<] t₀)
        (𝓝 (({q : Measure ℝ × ℝ | t₀ ≤ q.2}).indicator (fun q => belEval φ q.1) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hq, lt_of_lt_of_le (mem_Iio.1 hs) hq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
      h_ind_meas h_bd (integrable_const _) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : Measure ℝ × ℝ | t₀ ≤ q.2} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  have hcomb : Tendsto (fun s => (f.real {q : Measure ℝ × ℝ | s < q.2})⁻¹ *
      ∫ q in {q : Measure ℝ × ℝ | s < q.2}, belEval φ q.1 ∂f)
      (𝓝[<] t₀) (𝓝 ((f.real {q : Measure ℝ × ℝ | t₀ ≤ q.2})⁻¹ *
        ∫ q in {q : Measure ℝ × ℝ | t₀ ≤ q.2}, belEval φ q.1 ∂f)) :=
    (hm_tend.inv₀ hr_pos).mul hb_tend
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < f {q : Measure ℝ × ℝ | s < q.2} :=
    hpos.trans_le (measure_mono fun q (hq : t₀ ≤ q.2) => show s < q.2 from lt_of_lt_of_le (mem_Iio.1 hs) hq)
  exact (contBeliefC_setIntegral_eval hf hs_pos φ).symm

private lemma simpleFiltrationC_atom (f : Measure (Measure ℝ × ℝ)) (s : ℝ)
    {A : Set (Measure ℝ × ℝ)} (hA : MeasurableSet[simpleFiltrationC f s] A) :
    ({ω : Measure ℝ × ℝ | s < ω.2} ⊆ A) ∨ Disjoint {ω : Measure ℝ × ℝ | s < ω.2} A := by
  let S : Set (Measure ℝ × ℝ) := {ω | s < ω.2}
  refine @MeasurableSpace.generateFrom_induction _
    ({A | ∃ r ≤ s, ∃ B : Set (Measure ℝ), MeasurableSet B ∧ A = (fun ω => simplePathC f ω r) ⁻¹' B} ∪
      {A | ∃ r ≤ s, A = {ω : Measure ℝ × ℝ | ω.2 ≤ r}})
    (fun A _ => (S ⊆ A) ∨ Disjoint S A) ?_ ?_ ?_ ?_ A hA
  · rintro A (⟨r, hrs, B, -, rfl⟩ | ⟨r, hrs, rfl⟩) _
    · by_cases hmem : contBeliefC f r ∈ B
      · refine Or.inl fun ω hω => ?_
        have hrω : r < ω.2 := lt_of_le_of_lt hrs hω
        simpa [simplePathC, hrω] using hmem
      · refine Or.inr (Set.disjoint_left.2 fun ω hω hωA => ?_)
        have hrω : r < ω.2 := lt_of_le_of_lt hrs hω
        exact hmem (by simpa [simplePathC, hrω] using hωA)
    · refine Or.inr (Set.disjoint_left.2 fun ω hω hωA => ?_)
      exact not_lt.2 (hωA.trans hrs) hω
  · exact Or.inr (disjoint_empty S)
  · rintro A _ (hsub | hdisj)
    · exact Or.inr (Set.disjoint_left.2 fun ω hω hωc => hωc (hsub hω))
    · exact Or.inl fun ω hω hωA => (Set.disjoint_left.1 hdisj) hω hωA
  · rintro F _ hF
    by_cases hex : ∃ n, S ⊆ F n
    · rcases hex with ⟨n, hn⟩
      exact Or.inl fun ω hω => mem_iUnion.2 ⟨n, hn hω⟩
    · push Not at hex
      have hdisj : ∀ n, Disjoint S (F n) := fun n => (hF n).resolve_left (hex n)
      exact Or.inr (Set.disjoint_left.2 fun ω hω hωU => by
        rcases mem_iUnion.1 hωU with ⟨n, hn⟩
        exact (Set.disjoint_left.1 (hdisj n)) hω hn)

private lemma simpleFiltrationC_isFiltration (f : Measure (Measure ℝ × ℝ)) :
    IsFiltration (inferInstance : MeasurableSpace (Measure ℝ × ℝ)) (simpleFiltrationC f) := by
  refine ⟨fun s t hst => MeasurableSpace.generateFrom_mono ?_, fun t => MeasurableSpace.generateFrom_le ?_⟩
  · rintro A (⟨r, hrs, B, hB, rfl⟩ | ⟨r, hrs, rfl⟩)
    · exact Or.inl ⟨r, hrs.trans hst, B, hB, rfl⟩
    · exact Or.inr ⟨r, hrs.trans hst, rfl⟩
  · rintro A (⟨r, _, B, hB, rfl⟩ | ⟨r, _, rfl⟩)
    · have hm : Measurable (fun ω : Measure ℝ × ℝ => simplePathC f ω r) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
      exact hm hB
    · exact measurable_snd measurableSet_Iic

private lemma lemma_6_part2 (C : ContModel) (hC : C.Standing)
    {g : Measure (ℝ × ℝ)} (hg : C.FeasibleR1 g)
    {f : Measure (Measure ℝ × ℝ)} (hf : C.InDeltaMu0B f) (hproj : meanProj f = g) :
    C.IsFeasibleC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) ∧
      C.IsObedientC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) Prod.snd ∧
      C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd = ∫ p, C.V p.1 p.2 ∂g := by
  haveI : IsProbabilityMeasure f := hf.1
  have hf_ae : ∀ᵐ p ∂f, IsBelief p.1 ∧ p.2 ∈ C.T := hf.2.1
  have hae_bel : ∀ᵐ p ∂f, isBel p.1 := hf_ae.mono fun p hp => (isBelief_iff_isBel _).1 hp.1
  let fT : Measure ℝ := f.map Prod.snd
  haveI : IsProbabilityMeasure fT := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hfT_supp : fT C.Tᶜ = 0 := by
    dsimp [fT, ContModel.T]
    rw [Measure.map_apply measurable_snd isClosed_Icc.measurableSet.compl]
    have hsub : Prod.snd ⁻¹' (Icc 0 C.Tbar)ᶜ ⊆ {p : Measure ℝ × ℝ | ¬ (IsBelief p.1 ∧ p.2 ∈ C.T)} :=
      fun p hp h => hp h.2
    exact measure_mono_null hsub (ae_iff.1 hf_ae)
  have hfT_ae_supp : ∀ᵐ t ∂fT, InSupport fT t := ae_inSupport_real fT
  have h_open_ns : IsOpen {t : ℝ | ¬ InSupport fT t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    simp only [InSupport, not_forall, not_lt, nonpos_iff_eq_zero] at ht
    rcases ht with ⟨s, hs, hfs⟩
    rcases mem_nhds_iff.1 hs with ⟨u, hus, hu_open, htu⟩
    refine mem_nhds_iff.2 ⟨u, fun t' ht' => ?_, hu_open, htu⟩
    simp only [Set.mem_setOf_eq, InSupport, not_forall, not_lt, nonpos_iff_eq_zero]
    exact ⟨u, hu_open.mem_nhds ht', measure_mono_null hus hfs⟩
  have hf_ae_supp : ∀ᵐ p ∂f, InSupport fT p.2 := by
    rw [ae_iff]
    change f (Prod.snd ⁻¹' {t : ℝ | ¬ InSupport fT t}) = 0
    rw [← Measure.map_apply measurable_snd h_open_ns.measurableSet]
    exact ae_iff.1 hfT_ae_supp
  let supT : ℝ := sSup {t : ℝ | InSupport fT t}
  have hsup_bdd : BddAbove {t : ℝ | InSupport fT t} := by
    refine ⟨C.Tbar, fun t ht => ?_⟩
    by_contra hgt
    have hpos : 0 < fT C.Tᶜ := ht C.Tᶜ (isClosed_Icc.isOpen_compl.mem_nhds fun h => hgt h.2)
    rw [hfT_supp] at hpos
    exact lt_irrefl 0 hpos
  have hsup_ne : {t : ℝ | InSupport fT t}.Nonempty := by
    rcases hfT_ae_supp.exists with ⟨t, ht⟩
    exact ⟨t, ht⟩
  have h_pos_of_lt : ∀ s, s < supT → 0 < f {q | s < q.2} := by
    intro s hs
    rw [lt_csSup_iff hsup_bdd hsup_ne] at hs
    rcases hs with ⟨t', ht', hst'⟩
    have hpos : 0 < fT (Ioi s) := ht' (Ioi s) (isOpen_Ioi.mem_nhds hst')
    rwa [Measure.map_apply measurable_snd measurableSet_Ioi] at hpos
  have hae_top : ∀ᵐ p ∂f, p.2 ≤ supT ∧ (p.2 = supT → 0 < f {q | q.2 = supT}) := by
    have hae1 : ∀ᵐ p ∂f, p.2 ≤ supT := hf_ae_supp.mono fun p hp => le_csSup hsup_bdd hp
    have hae2 : ∀ᵐ p ∂f, p.2 = supT → 0 < f {q | q.2 = supT} := by
      by_cases h0 : f {q | q.2 = supT} = 0
      · have hne : ∀ᵐ p ∂f, p.2 ≠ supT := by
          rw [ae_iff]; convert h0 using 2; ext p; simp
        exact hne.mono fun p hp heq => absurd heq hp
      · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.2 h0
    exact hae1.and hae2
  have h_path : ∀ᵐ ω ∂f, (∀ t ∈ C.T, IsBelief (simplePathC f ω t)) ∧
      ∀ φ : ℝ →ᵇ ℝ, IsCadlagOn C.Tbar (fun t => ∫ θ, φ θ ∂(simplePathC f ω t)) := by
    filter_upwards [hf_ae, hae_top] with p ⟨hpB, hpT⟩ ⟨hp_le, hp_top⟩
    refine ⟨fun t _ => ?_, fun φ => ⟨fun t _ => ?_, fun t _ => ?_⟩⟩
    · dsimp [simplePathC]
      split_ifs with htp
      · exact contBeliefC_isBelief hf (h_pos_of_lt t (htp.trans_le hp_le))
      · exact hpB
    · dsimp [ContinuousWithinAt, simplePathC]
      by_cases htp : t < p.2
      · have hpos_t : 0 < f {q | t < q.2} := h_pos_of_lt t (htp.trans_le hp_le)
        have hcont := tendsto_contBeliefC_right hf hpos_t φ
        have hev : ∀ᶠ s in 𝓝[Ici t] t, (∫ θ, φ θ ∂(simplePathC f p s)) =
            ∫ θ, φ θ ∂(contBeliefC f s) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htp)] with s hs
          simp [simplePathC, mem_Iio.1 hs]
        rw [if_pos htp]
        exact hcont.congr' (hev.mono fun _ h => h.symm)
      · have hev : ∀ᶠ s in 𝓝[Ici t] t, (∫ θ, φ θ ∂(simplePathC f p s)) = ∫ θ, φ θ ∂p.1 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hns : ¬ s < p.2 := not_lt.2 ((not_lt.1 htp).trans hs)
          simp [simplePathC, hns]
        rw [if_neg htp]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · dsimp [simplePathC]
      by_cases hpt : p.2 < t
      · refine ⟨∫ θ, φ θ ∂p.1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpt)] with s hs
        simp [simplePathC, (mem_Ioi.1 hs).not_gt]
      · have hle : t ≤ p.2 := not_lt.1 hpt
        have hpos_le : 0 < f {q | t ≤ q.2} := by
          by_cases hlt : t < supT
          · exact (h_pos_of_lt t hlt).trans_le (measure_mono fun q (h : t < q.2) => show t ≤ q.2 from h.le)
          · have hteq : t = supT := le_antisymm (hle.trans hp_le) (not_lt.1 hlt)
            have hpeq : p.2 = supT := le_antisymm hp_le (hteq ▸ hle)
            exact (hp_top hpeq).trans_le
              (measure_mono fun q (hq : q.2 = supT) => show t ≤ q.2 from (hteq ▸ hq).ge)
        have hcont := tendsto_contBeliefC_left hf hpos_le φ
        refine ⟨_, hcont.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [simplePathC, (mem_Iio.1 hs).trans_le hle]
  -- Filtration, measurability, martingale, initial condition
  have h_meas_t : ∀ t ∈ C.T, Measurable[simpleFiltrationC f t] (fun ω => simplePathC f ω t) := by
    intro t _ B hB
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨t, le_rfl, B, hB, rfl⟩)
  have h_mart : ∀ B : Set ℝ, MeasurableSet B → ∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar →
      f[fun ω => (simplePathC f ω t).real B | simpleFiltrationC f s] =ᵐ[f]
        fun ω => (simplePathC f ω s).real B := by
    intro B hB s t hs hst ht
    have hsT : s ∈ C.T := ⟨hs, hst.trans ht⟩
    have htT : t ∈ C.T := ⟨hs.trans hst, ht⟩
    have hsm_s : Measurable[simpleFiltrationC f s] (fun ω => (simplePathC f ω s).real B) :=
      ((Measure.measurable_coe hB).ennreal_toReal).comp (h_meas_t s hsT)
    have hint_s : Integrable (fun ω => (simplePathC f ω s).real B) f := by
      refine Integrable.of_bound
        (hsm_s.mono ((simpleFiltrationC_isFiltration f).2 s) le_rfl).aestronglyMeasurable 1 ?_
      filter_upwards [h_path] with ω hω
      haveI := (hω.1 s hsT).1
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hint_t : Integrable (fun ω => (simplePathC f ω t).real B) f := by
      have hm := (Measure.measurable_coe hB).ennreal_toReal.comp (h_meas_t t htT)
      refine Integrable.of_bound
        (hm.mono ((simpleFiltrationC_isFiltration f).2 t) le_rfl).aestronglyMeasurable 1 ?_
      filter_upwards [h_path] with ω hω
      haveI := (hω.1 t htT).1
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((simpleFiltrationC_isFiltration f).2 s)
      hint_t (fun _ _ _ => hint_s.integrableOn) (fun A hA _ => ?_) hsm_s.aestronglyMeasurable).symm
    have hA_meas : MeasurableSet A := (simpleFiltrationC_isFiltration f).2 s _ hA
    let S_le : Set (Measure ℝ × ℝ) := {ω | ω.2 ≤ s}
    let S_gt : Set (Measure ℝ × ℝ) := {ω | s < ω.2}
    have hS_le : MeasurableSet S_le := measurable_snd measurableSet_Iic
    have hS_gt : MeasurableSet S_gt := measurableSet_lt measurable_const measurable_snd
    have hdisj : Disjoint S_le S_gt := by
      rw [Set.disjoint_left]; rintro ω (h1 : ω.2 ≤ s) (h2 : s < ω.2); exact not_le.2 h2 h1
    have hunion : A = (A ∩ S_le) ∪ (A ∩ S_gt) := by
      ext ω; simp only [mem_union, mem_inter_iff, Set.mem_setOf_eq, S_le, S_gt]
      by_cases h : ω.2 ≤ s <;> simp [h, not_le.1]
    have hdisjA : Disjoint (A ∩ S_le) (A ∩ S_gt) :=
      hdisj.mono inter_subset_right inter_subset_right
    rw [hunion,
      setIntegral_union hdisjA (hA_meas.inter hS_gt) hint_s.integrableOn hint_s.integrableOn,
      setIntegral_union hdisjA (hA_meas.inter hS_gt) hint_t.integrableOn hint_t.integrableOn]
    have h_le_eq : ∫ ω in A ∩ S_le, (simplePathC f ω s).real B ∂f =
        ∫ ω in A ∩ S_le, (simplePathC f ω t).real B ∂f := by
      refine setIntegral_congr_fun (hA_meas.inter hS_le) fun ω hω => ?_
      have h1 : ¬ s < ω.2 := not_lt.2 hω.2
      have h2 : ¬ t < ω.2 := not_lt.2 (hω.2.trans hst)
      simp [simplePathC, h1, h2]
    have h_gt_eq : ∫ ω in A ∩ S_gt, (simplePathC f ω s).real B ∂f =
        ∫ ω in A ∩ S_gt, (simplePathC f ω t).real B ∂f := by
      rcases simpleFiltrationC_atom f s hA with hsub | hdisj_S
      · have hinter : A ∩ S_gt = S_gt := Set.inter_eq_right.2 hsub
        rw [hinter]
        have h_lhs : ∫ ω in S_gt, (simplePathC f ω s).real B ∂f = ∫ ω in S_gt, ω.1.real B ∂f := by
          have h1 : ∫ ω in S_gt, (simplePathC f ω s).real B ∂f =
              ∫ _ω in S_gt, (contBeliefC f s).real B ∂f :=
            setIntegral_congr_fun hS_gt fun ω hω => by simp [simplePathC, show s < ω.2 from hω]
          rw [h1, setIntegral_const, smul_eq_mul]
          by_cases hS0 : f S_gt = 0
          · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure]
            simp [measureReal_def, hS0]
          · have hr_pos : 0 < f.real S_gt := by
              rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S_gt)
            dsimp [contBeliefC]
            simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
              ENNReal.toReal_inv]
            simp_rw [← measureReal_def]
            rw [contBeliefC_real_apply hf hS_gt hB, mul_inv_cancel_left₀ hr_pos.ne']
        let S_st : Set (Measure ℝ × ℝ) := {ω | s < ω.2 ∧ ω.2 ≤ t}
        let S_t : Set (Measure ℝ × ℝ) := {ω | t < ω.2}
        have hS_st_meas : MeasurableSet S_st :=
          (measurableSet_lt measurable_const measurable_snd).inter (measurable_snd measurableSet_Iic)
        have hS_t_meas : MeasurableSet S_t := measurableSet_lt measurable_const measurable_snd
        have hdisj2 : Disjoint S_st S_t := by
          rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ (h2 : t < ω.2); exact not_le.2 h2 h1
        have hunion2 : S_gt = S_st ∪ S_t := by
          ext ω; simp only [mem_union, Set.mem_setOf_eq, S_gt, S_st, S_t]
          constructor
          · intro hω; by_cases h : ω.2 ≤ t <;> [exact Or.inl ⟨hω, h⟩; exact Or.inr (not_le.1 h)]
          · rintro (⟨h1, _⟩ | h2); exact h1; exact hst.trans_lt h2
        have hω1_int : Integrable (fun ω : Measure ℝ × ℝ => ω.1.real B) f := by
          refine Integrable.of_bound
            (((Measure.measurable_coe hB).ennreal_toReal).comp measurable_fst).aestronglyMeasurable 1 ?_
          exact hae_bel.mono fun ω hω => by
            haveI := ((isBelief_iff_isBel _).2 hω).1
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        have h_rhs : ∫ ω in S_gt, (simplePathC f ω t).real B ∂f = ∫ ω in S_gt, ω.1.real B ∂f := by
          rw [hunion2, setIntegral_union hdisj2 hS_t_meas hint_t.integrableOn hint_t.integrableOn,
            setIntegral_union hdisj2 hS_t_meas hω1_int.integrableOn hω1_int.integrableOn]
          have h1 : ∫ ω in S_st, (simplePathC f ω t).real B ∂f = ∫ ω in S_st, ω.1.real B ∂f :=
            setIntegral_congr_fun hS_st_meas fun ω hω => by simp [simplePathC, not_lt.2 hω.2]
          have h2 : ∫ ω in S_t, (simplePathC f ω t).real B ∂f = ∫ ω in S_t, ω.1.real B ∂f := by
            have heq2 : ∫ ω in S_t, (simplePathC f ω t).real B ∂f =
                ∫ _ω in S_t, (contBeliefC f t).real B ∂f :=
              setIntegral_congr_fun hS_t_meas fun ω hω => by simp [simplePathC, show t < ω.2 from hω]
            rw [heq2, setIntegral_const, smul_eq_mul]
            by_cases hS0 : f S_t = 0
            · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure]
              simp [measureReal_def, hS0]
            · have hr_pos : 0 < f.real S_t := by
                rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S_t)
              dsimp [contBeliefC]
              simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
                ENNReal.toReal_inv]
              simp_rw [← measureReal_def]
              rw [contBeliefC_real_apply hf hS_t_meas hB, mul_inv_cancel_left₀ hr_pos.ne']
          rw [h1, h2]
        rw [h_lhs, h_rhs]
      · have hemp : A ∩ S_gt = ∅ := disjoint_iff_inter_eq_empty.1 hdisj_S.symm
        simp [hemp]
    rw [h_le_eq, h_gt_eq]
  have h_init : ∀ B : Set ℝ, MeasurableSet B → ∫ ω, (simplePathC f ω 0).real B ∂f = C.μ0.real B := by
    intro B hB
    have h0T : (0 : ℝ) ∈ C.T := ⟨le_rfl, hC.Tbar_pos.le⟩
    have h0_int : Integrable (fun ω => (simplePathC f ω 0).real B) f := by
      have hm := (Measure.measurable_coe hB).ennreal_toReal.comp (h_meas_t 0 h0T)
      refine Integrable.of_bound
        (hm.mono ((simpleFiltrationC_isFiltration f).2 0) le_rfl).aestronglyMeasurable 1 ?_
      filter_upwards [h_path] with ω hω
      haveI := (hω.1 0 h0T).1
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hω1_int : Integrable (fun ω : Measure ℝ × ℝ => ω.1.real B) f := by
      refine Integrable.of_bound
        (((Measure.measurable_coe hB).ennreal_toReal).comp measurable_fst).aestronglyMeasurable 1 ?_
      exact hae_bel.mono fun ω hω => by
        haveI := ((isBelief_iff_isBel _).2 hω).1
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    let S_le0 : Set (Measure ℝ × ℝ) := {ω | ω.2 ≤ 0}
    let S_gt0 : Set (Measure ℝ × ℝ) := {ω | 0 < ω.2}
    have hS_le0 : MeasurableSet S_le0 := measurable_snd measurableSet_Iic
    have hS_gt0 : MeasurableSet S_gt0 := measurableSet_lt measurable_const measurable_snd
    have hdisj : Disjoint S_le0 S_gt0 := by
      rw [Set.disjoint_left]; rintro ω (h1 : ω.2 ≤ 0) (h2 : 0 < ω.2); exact not_le.2 h2 h1
    have hunion : (univ : Set (Measure ℝ × ℝ)) = S_le0 ∪ S_gt0 := by
      ext ω; simp only [mem_univ, mem_union, Set.mem_setOf_eq, S_le0, S_gt0, true_iff]; exact le_or_gt _ _
    have h_lhs : ∫ ω, (simplePathC f ω 0).real B ∂f =
        (∫ ω in S_le0, (simplePathC f ω 0).real B ∂f) + ∫ ω in S_gt0, (simplePathC f ω 0).real B ∂f := by
      rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt0 h0_int.integrableOn h0_int.integrableOn]
    have h_rhs : ∫ ω, ω.1.real B ∂f =
        (∫ ω in S_le0, ω.1.real B ∂f) + ∫ ω in S_gt0, ω.1.real B ∂f := by
      rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt0 hω1_int.integrableOn hω1_int.integrableOn]
    have h1 : ∫ ω in S_le0, (simplePathC f ω 0).real B ∂f = ∫ ω in S_le0, ω.1.real B ∂f :=
      setIntegral_congr_fun hS_le0 fun ω (hω : ω.2 ≤ 0) => by simp [simplePathC, not_lt.2 hω]
    have h2 : ∫ ω in S_gt0, (simplePathC f ω 0).real B ∂f = ∫ ω in S_gt0, ω.1.real B ∂f := by
      have heq2 : ∫ ω in S_gt0, (simplePathC f ω 0).real B ∂f =
          ∫ _ω in S_gt0, (contBeliefC f 0).real B ∂f :=
        setIntegral_congr_fun hS_gt0 fun ω hω => by simp [simplePathC, show 0 < ω.2 from hω]
      rw [heq2, setIntegral_const, smul_eq_mul]
      by_cases hS0 : f S_gt0 = 0
      · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure]
        simp [measureReal_def, hS0]
      · have hr_pos : 0 < f.real S_gt0 := by
          rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S_gt0)
        dsimp [contBeliefC]
        simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv]
        simp_rw [← measureReal_def]
        rw [contBeliefC_real_apply hf hS_gt0 hB, mul_inv_cancel_left₀ hr_pos.ne']
    rw [h_lhs, h1, h2, ← h_rhs, hf.2.2 B hB]
  have h_feas : C.IsFeasibleC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) :=
    ⟨hf.1, simpleFiltrationC_isFiltration f, h_path, h_meas_t, h_mart, h_init⟩
  -- Obedience
  have h_aem_proj : AEMeasurable (fun p : Measure ℝ × ℝ => (meanOf p.1, p.2)) f := by
    have hm1 : Measurable (fun p : Measure ℝ × ℝ => belEval clamp01 p.1) :=
      (measurable_belEval continuous_clamp01).comp measurable_fst
    have hae1 : (fun p : Measure ℝ × ℝ => meanOf p.1) =ᵐ[f] fun p => belEval clamp01 p.1 :=
      hae_bel.mono fun p hp => by simp [belEval, hp, meanOf_eq_integral_clamp01 hp]
    exact (hm1.aemeasurable.congr hae1.symm).prodMk measurable_snd.aemeasurable
  have h_obed : C.IsObedientC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) Prod.snd := by
    refine ⟨⟨hf_ae.mono fun _ h => h.2, fun t =>
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, le_rfl, rfl⟩)⟩, fun τ' hτ' => ?_⟩
    have hτ'_T : ∀ᵐ ω ∂f, τ' ω ∈ C.T := hτ'.1
    have hτ'_meas : Measurable τ' :=
      measurable_of_Iic fun t => (simpleFiltrationC_isFiltration f).2 t _ (hτ'.2 t)
    obtain ⟨KU, hKU⟩ := hC.U_bdd
    have hU_rhs_eq : C.stopValueUC f (fun s ω => simplePathC f ω s) Prod.snd =
        ∫ ω, C.U (meanOf ω.1) ω.2 ∂f := by
      dsimp [ContModel.stopValueUC]
      congr 1; ext ω; simp [simplePathC]
    have hU_rhs_int : Integrable (fun ω : Measure ℝ × ℝ => C.U (meanOf ω.1) ω.2) f := by
      have hm : AEStronglyMeasurable (fun ω : Measure ℝ × ℝ => C.U (meanOf ω.1) ω.2) f :=
        hC.U_meas.comp_aemeasurable h_aem_proj |>.aestronglyMeasurable
      refine Integrable.of_bound hm KU ?_
      filter_upwards [hf_ae, hae_bel] with ω hω hbel
      exact hKU (meanOf ω.1, ω.2) ⟨meanOf_mem_Icc hbel, hω.2⟩
    let E : Set ℝ := {t ∈ C.Tint | {ω : Measure ℝ × ℝ | t < ω.2} ⊆ {ω | τ' ω ≤ t}}
    have hE_disj : ∀ t ∈ C.Tint, t ∉ E → ∀ ω : Measure ℝ × ℝ, t < ω.2 → t < τ' ω := by
      intro t ht htE ω hω
      have hnot_sub : ¬ ({ω' : Measure ℝ × ℝ | t < ω'.2} ⊆ {ω' | τ' ω' ≤ t}) :=
        fun h => htE ⟨ht, h⟩
      have hdisj := (simpleFiltrationC_atom f t (hτ'.2 t)).resolve_left hnot_sub
      exact not_le.1 fun hle => (Set.disjoint_left.1 hdisj) hω hle
    by_cases hE_ne : E.Nonempty
    · set tstar : ℝ := sInf E
      have hE_bdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
      have htstar_mem : tstar ∈ C.Tint := by
        have hE' := hE_ne
        obtain ⟨t₀, ht₀⟩ := hE'
        exact ⟨le_csInf hE_ne fun t ht => ht.1.1, (csInf_le hE_bdd ht₀).trans_lt ht₀.1.2⟩
      have htstar_T : tstar ∈ C.T := ⟨htstar_mem.1, htstar_mem.2.le⟩
      have h_le_tstar : ∀ ω : Measure ℝ × ℝ, τ' ω ∈ C.T → ω.2 ≤ tstar → ω.2 ≤ τ' ω := by
        intro ω hωτ hω_le
        by_contra hlt
        have hτlt : τ' ω < ω.2 := not_le.1 hlt
        let s := (τ' ω + ω.2) / 2
        have hs_mem : s ∈ C.Tint :=
          ⟨by dsimp [s]; linarith [hωτ.1, hτlt], by dsimp [s]; linarith [hω_le, htstar_mem.2, hτlt]⟩
        have hs_notE : s ∉ E := fun hsE => not_lt.2 (csInf_le hE_bdd hsE) (by dsimp [s]; linarith)
        have hlt' := hE_disj s hs_mem hs_notE ω (by dsimp [s]; linarith)
        dsimp [s] at hlt'; linarith
      have h_gt_tstar : ∀ ω : Measure ℝ × ℝ, τ' ω ∈ C.T → tstar < ω.2 → τ' ω = tstar := by
        intro ω hωτ hω_gt
        have h1 : tstar ≤ τ' ω := by
          by_contra hlt
          have hτlt : τ' ω < tstar := not_le.1 hlt
          let s := (τ' ω + tstar) / 2
          have hs_mem : s ∈ C.Tint :=
            ⟨by dsimp [s]; linarith [hωτ.1, htstar_mem.1], by dsimp [s]; linarith [htstar_mem.2, hτlt]⟩
          have hs_notE : s ∉ E := fun hsE => not_lt.2 (csInf_le hE_bdd hsE) (by dsimp [s]; linarith)
          have hlt' := hE_disj s hs_mem hs_notE ω (by dsimp [s]; linarith)
          dsimp [s] at hlt'; linarith
        have h2 : τ' ω ≤ tstar := by
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨t₁, ht₁E, ht₁_lt⟩ := (csInf_lt_iff hE_bdd hE_ne).1
            (lt_min (lt_add_of_pos_right tstar hε) hω_gt)
          exact (ht₁E.2 (ht₁_lt.trans_le (min_le_right _ _))).trans_lt (ht₁_lt.trans_le (min_le_left _ _))
        exact le_antisymm h2 h1
      let S_le : Set (Measure ℝ × ℝ) := {ω | ω.2 ≤ tstar}
      let S_gt : Set (Measure ℝ × ℝ) := {ω | tstar < ω.2}
      have hS_le : MeasurableSet S_le := measurable_snd measurableSet_Iic
      have hS_gt : MeasurableSet S_gt := measurableSet_lt measurable_const measurable_snd
      have hdisj : Disjoint S_le S_gt := by
        rw [Set.disjoint_left]; rintro ω (h1 : ω.2 ≤ tstar) (h2 : tstar < ω.2); exact not_le.2 h2 h1
      have hunion : (univ : Set (Measure ℝ × ℝ)) = S_le ∪ S_gt := by
        ext ω; simp only [mem_univ, mem_union, Set.mem_setOf_eq, S_le, S_gt, true_iff]; exact le_or_gt _ _
      have h_ae_eq : ∀ᵐ ω ∂f, C.U (meanOf (simplePathC f ω (τ' ω))) (τ' ω) =
          if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar := by
        filter_upwards [hτ'_T] with ω hωτ
        by_cases hle : ω.2 ≤ tstar
        · rw [if_pos hle]
          simp [simplePathC, not_lt.2 (h_le_tstar ω hωτ hle)]
        · rw [if_neg hle]
          have hτ_eq := h_gt_tstar ω hωτ (not_le.1 hle)
          rw [hτ_eq]
          simp [simplePathC, not_le.1 hle]
      have h_if_int : Integrable (fun ω : Measure ℝ × ℝ =>
          if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar) f := by
        have hm_mean : AEMeasurable (fun ω : Measure ℝ × ℝ => meanOf ω.1) f :=
          ((measurable_belEval continuous_clamp01).comp measurable_fst).aemeasurable.congr
            (hae_bel.mono fun p hp => show belEval clamp01 p.1 = meanOf p.1 by
              simp [belEval, hp, meanOf_eq_integral_clamp01 hp])
        have h_eq_ind : (fun ω : Measure ℝ × ℝ =>
            if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar) =
            fun ω => S_le.indicator (fun ω => C.U (meanOf ω.1) (τ' ω)) ω +
              S_gt.indicator (fun _ => C.U (meanOf (contBeliefC f tstar)) tstar) ω := by
          ext ω
          by_cases h : ω.2 ≤ tstar
          · simp [S_le, S_gt, h]
          · simp [S_le, S_gt, h, not_le.1 h]
        have hm : AEStronglyMeasurable (fun ω : Measure ℝ × ℝ =>
            if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar) f := by
          rw [h_eq_ind]
          exact ((hC.U_meas.comp_aemeasurable (hm_mean.prodMk hτ'_meas.aemeasurable)).aestronglyMeasurable.indicator hS_le).add
            (aestronglyMeasurable_const.indicator hS_gt)
        refine Integrable.of_bound hm (max KU |C.U (meanOf (contBeliefC f tstar)) tstar|) ?_
        filter_upwards [hf_ae, hae_bel, hτ'_T] with ω _ hbel hωτ
        by_cases hle : ω.2 ≤ tstar
        · rw [if_pos hle]; exact le_max_of_le_left (hKU (meanOf ω.1, τ' ω) ⟨meanOf_mem_Icc hbel, hωτ⟩)
        · rw [if_neg hle]; exact le_max_right _ _
      rw [ContModel.stopValueUC, hU_rhs_eq, integral_congr_ae h_ae_eq]
      have h_split_l : ∫ ω, (if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar) ∂f =
          (∫ ω in S_le, if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar ∂f) +
          ∫ ω in S_gt, if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar ∂f := by
        rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt h_if_int.integrableOn h_if_int.integrableOn]
      have h_split_r : ∫ ω, C.U (meanOf ω.1) ω.2 ∂f =
          (∫ ω in S_le, C.U (meanOf ω.1) ω.2 ∂f) + ∫ ω in S_gt, C.U (meanOf ω.1) ω.2 ∂f := by
        rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt hU_rhs_int.integrableOn hU_rhs_int.integrableOn]
      rw [h_split_l, h_split_r]
      refine add_le_add ?_ ?_
      · refine setIntegral_mono_ae_restrict h_if_int.integrableOn hU_rhs_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae (hf_ae.and (hae_bel.and hτ'_T)), ae_restrict_mem hS_le] with
          ω ⟨hω, hbel, hωτ⟩ hle
        dsimp [S_le] at hle
        rw [if_pos hle]
        exact hC.U_antitone (meanOf ω.1) (meanOf_mem_Icc hbel) hω.2 hωτ (h_le_tstar ω hωτ hle)
      · have h_gt_lhs : ∫ ω in S_gt,
            (if ω.2 ≤ tstar then C.U (meanOf ω.1) (τ' ω) else C.U (meanOf (contBeliefC f tstar)) tstar) ∂f =
            ∫ _ω in S_gt, C.U (meanOf (contBeliefC f tstar)) tstar ∂f :=
          setIntegral_congr_fun hS_gt fun ω (hω : tstar < ω.2) => if_neg (not_le.2 hω)
        rw [h_gt_lhs, setIntegral_const, smul_eq_mul]
        by_cases hS0 : f S_gt = 0
        · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure]
          simp [measureReal_def, hS0]
        · have hS_pos : 0 < f S_gt := pos_iff_ne_zero.2 hS0
          have hr_pos : 0 < f.real S_gt := by
            rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S_gt)
          have h_mean_cb : meanOf (contBeliefC f tstar) =
              (∫ p in {p : ℝ × ℝ | tstar < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | tstar < p.2} := by
            have hbel_cb := (isBelief_iff_isBel _).1 (contBeliefC_isBelief hf hS_pos)
            rw [meanOf_eq_integral_clamp01 hbel_cb]
            change ∫ θ, clamp01BCF θ ∂(contBeliefC f tstar) = _
            rw [contBeliefC_setIntegral_eval hf hS_pos clamp01BCF]
            have h_eq1 : ∫ p in S_gt, belEval (clamp01BCF : ℝ → ℝ) p.1 ∂f =
                ∫ p in S_gt, meanOf p.1 ∂f := by
              refine setIntegral_congr_ae hS_gt (hae_bel.mono fun p hp _ => ?_)
              simp [belEval, hp, clamp01BCF, meanOf_eq_integral_clamp01 hp]
            have h_eq2 : ∫ p in {p : ℝ × ℝ | tstar < p.2}, p.1 ∂g = ∫ p in S_gt, meanOf p.1 ∂f := by
              rw [← hproj, meanProj, setIntegral_map (measurableSet_lt measurable_const measurable_snd)
                continuous_fst.measurable.aestronglyMeasurable h_aem_proj]
              rfl
            have hgS_eq : g.real {p : ℝ × ℝ | tstar < p.2} = f.real S_gt := by
              rw [← hproj, meanProj, measureReal_def, measureReal_def,
                Measure.map_apply_of_aemeasurable h_aem_proj (measurableSet_lt measurable_const measurable_snd)]
              rfl
            rw [h_eq1, h_eq2, hgS_eq, div_eq_mul_inv, mul_comm]
          have h_rhs_g : ∫ ω in S_gt, C.U (meanOf ω.1) ω.2 ∂f =
              ∫ p in {p : ℝ × ℝ | tstar < p.2}, C.U p.1 p.2 ∂g := by
            change ∫ ω in S_gt, Function.uncurry C.U (meanOf ω.1, ω.2) ∂f =
              ∫ p in {p : ℝ × ℝ | tstar < p.2}, Function.uncurry C.U p ∂g
            rw [← hproj, meanProj, setIntegral_map (measurableSet_lt measurable_const measurable_snd)
              hC.U_meas.aestronglyMeasurable h_aem_proj]
            rfl
          have hgS_eq : g.real {p : ℝ × ℝ | tstar < p.2} = f.real S_gt := by
            rw [← hproj, meanProj, measureReal_def, measureReal_def,
              Measure.map_apply_of_aemeasurable h_aem_proj (measurableSet_lt measurable_const measurable_snd)]
            rfl
          have hocc_t : 0 ≤ C.slack g tstar := hg.2.1 tstar htstar_mem
          dsimp [ContModel.slack] at hocc_t
          rw [h_mean_cb, h_rhs_g, hgS_eq]
          rw [hgS_eq] at hocc_t
          linarith
    · have h_ae_ge : ∀ᵐ ω ∂f, ω.2 ≤ τ' ω := by
        filter_upwards [hτ'_T, hf_ae] with ω hωτ hω
        by_contra hlt
        have hτlt : τ' ω < ω.2 := not_le.1 hlt
        have hτ_mem : τ' ω ∈ C.Tint := ⟨hωτ.1, hτlt.trans_le hω.2.2⟩
        have hnotE : τ' ω ∉ E := fun h => hE_ne ⟨_, h⟩
        exact lt_irrefl (τ' ω) (hE_disj (τ' ω) hτ_mem hnotE ω hτlt)
      have h_lhs_int : Integrable (fun ω => C.U (meanOf (simplePathC f ω (τ' ω))) (τ' ω)) f := by
        have h_ae_eq : ∀ᵐ ω ∂f, C.U (meanOf (simplePathC f ω (τ' ω))) (τ' ω) = C.U (meanOf ω.1) (τ' ω) :=
          h_ae_ge.mono fun ω hle => by simp [simplePathC, not_lt.2 hle]
        have hm_mean : AEMeasurable (fun ω : Measure ℝ × ℝ => meanOf ω.1) f :=
          ((measurable_belEval continuous_clamp01).comp measurable_fst).aemeasurable.congr
            (hae_bel.mono fun p hp => show belEval clamp01 p.1 = meanOf p.1 by
              simp [belEval, hp, meanOf_eq_integral_clamp01 hp])
        have hm : AEStronglyMeasurable (fun ω : Measure ℝ × ℝ => C.U (meanOf ω.1) (τ' ω)) f :=
          hC.U_meas.comp_aemeasurable (hm_mean.prodMk hτ'_meas.aemeasurable) |>.aestronglyMeasurable
        refine Integrable.of_bound (hm.congr (h_ae_eq.mono fun _ h => h.symm)) KU ?_
        filter_upwards [h_ae_eq, hae_bel, hτ'_T] with ω hω hbel hωτ
        rw [hω]; exact hKU (meanOf ω.1, τ' ω) ⟨meanOf_mem_Icc hbel, hωτ⟩
      rw [ContModel.stopValueUC, hU_rhs_eq]
      refine integral_mono_ae h_lhs_int hU_rhs_int ?_
      filter_upwards [h_ae_ge, hf_ae, hae_bel, hτ'_T] with ω hle hω hbel hωτ
      have hsp : simplePathC f ω (τ' ω) = ω.1 := by simp [simplePathC, not_lt.2 hle]
      rw [hsp]
      exact hC.U_antitone (meanOf ω.1) (meanOf_mem_Icc hbel) hω.2 hωτ hle
  have h_V_eq : C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd = ∫ p, C.V p.1 p.2 ∂g := by
    dsimp [ContModel.stopValueVC]
    have h1 : (fun ω : Measure ℝ × ℝ => C.V (meanOf (simplePathC f ω ω.2)) ω.2) =
        fun ω => C.V (meanOf ω.1) ω.2 := by
      ext ω; simp [simplePathC]
    rw [h1]
    change ∫ ω, Function.uncurry C.V (meanOf ω.1, ω.2) ∂f = ∫ p, Function.uncurry C.V p ∂g
    rw [← hproj, meanProj, integral_map h_aem_proj hC.V_meas.aestronglyMeasurable]
  exact ⟨h_feas, h_obed, h_V_eq⟩

/-! ## Section 4: Main Theorem -/

theorem solution (C : ContModel) (hC : C.Standing) :
    C.valuePC = C.valueR1 ∧
    ∀ g : Measure (ℝ × ℝ), C.SolvesR1 g →
      ∃ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f ∧ meanProj f = g ∧
        C.IsFeasibleC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) ∧
        C.IsObedientC f (simpleFiltrationC f) (fun s ω => simplePathC f ω s) Prod.snd ∧
        C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd = ∫ p, C.V p.1 p.2 ∂g ∧
        ((C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd : ℝ) : EReal) =
          C.valuePC := by
  have hval_eq : C.valuePC = C.valueR1 := by
    apply le_antisymm
    · rw [ContModel.valuePC]
      refine sSup_le ?_
      rintro v ⟨Ω, _, P, ℱ, μ, τ, hfeas, hobed, rfl⟩
      obtain ⟨hg_feas, hV_eq⟩ := lemma_6_part1 C hC hfeas hobed
      rw [hV_eq]
      exact le_iSup₂ (f := fun g (_ : C.FeasibleR1 g) => ((∫ p, C.V p.1 p.2 ∂g : ℝ) : EReal)) _ hg_feas
    · rw [ContModel.valueR1]
      refine iSup₂_le fun g hg => ?_
      obtain ⟨f, hf, hproj⟩ := (PersuasionStopping.lemma_7 C hC.Tbar_pos hC.prior_prob hC.prior_supp).2 g hg.1 hg.2.2
      obtain ⟨hfeas, hobed, hV_eq⟩ := lemma_6_part2 C hC hg hf hproj
      rw [← hV_eq]
      exact le_sSup ⟨Measure ℝ × ℝ, inferInstance, f, simpleFiltrationC f,
        fun s ω => simplePathC f ω s, Prod.snd, hfeas, hobed, rfl⟩
  refine ⟨hval_eq, fun g ⟨hg_feas, hg_max⟩ => ?_⟩
  obtain ⟨f, hf, hproj⟩ := (PersuasionStopping.lemma_7 C hC.Tbar_pos hC.prior_prob hC.prior_supp).2 g hg_feas.1 hg_feas.2.2
  obtain ⟨hfeas, hobed, hV_eq⟩ := lemma_6_part2 C hC hg_feas hf hproj
  have h_att : ((C.stopValueVC f (fun s ω => simplePathC f ω s) Prod.snd : ℝ) : EReal) = C.valuePC := by
    rw [hval_eq, hV_eq, ContModel.valueR1]
    apply le_antisymm
    · exact le_iSup₂ (f := fun g' (_ : C.FeasibleR1 g') => ((∫ p, C.V p.1 p.2 ∂g' : ℝ) : EReal)) g hg_feas
    · exact iSup₂_le fun g' hg' => EReal.coe_le_coe_iff.2 (hg_max g' hg')
  exact ⟨f, hf, hproj, hfeas, hobed, hV_eq, h_att⟩
