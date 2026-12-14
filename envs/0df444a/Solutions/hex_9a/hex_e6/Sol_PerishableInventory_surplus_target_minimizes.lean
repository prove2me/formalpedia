-- Prove2me | solution 1 for PerishableInventory.surplus_target_minimizes
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:53.204355+00:00
-- url     : https://prove2.me/submissions/0ad2f1c2-0442-47ad-8ac3-3d45021409c0

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `surplus_target_minimizes`. With `a(s) = (p + h) F(s) + c P(Z ≤ s)`, the function
`φ(s) = g(s) + c E(s - Z)⁺` has the subgradient `a(s) - p` at every `s`:
`φ(y) ≥ φ(s) + (y - s)(a(s) - p)`. The function `a` is nondecreasing and right-continuous, and
`s₀ = inf {s ≥ 0 : a(s) ≥ p}`. Hence `a(s₀) ≥ p`, `a < p` on `[0, s₀)`, and `s₀` is the smallest
minimizer of `φ` on `[0, ∞)`. For `m = 1`, `P(Z ≤ s) = F(s)`, so `s₀` is the newsvendor target
with overage cost `h + c`. -/

lemma ra_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma ra_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (ra_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
lemma ra_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- `(y - Z)⁺` is integrable when `Z ≥ 0` almost surely. -/
lemma ra_int_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (y : ℝ) :
    Integrable (fun ω => max 0 (y - Z ω)) P := by
  refine Integrable.of_bound (measurable_const.max (measurable_const.sub hZ)).aestronglyMeasurable
    |y| ?_
  filter_upwards [hZ0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (by linarith [le_abs_self y])

lemma ra_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

/-- Subgradient of `g` at `s`: `g(y) ≥ g(s) + (y - s)((p + h) F(s) - p)` for all `y`. -/
lemma ra_g_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iic s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x ≤ s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic s from hx),
        max_eq_left (by linarith [not_le.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_le.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((ra_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (ra_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (ra_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (ra_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Subgradient of `E(s - Z)⁺` at `s`: `E(y - Z)⁺ ≥ E(s - Z)⁺ + (y - s) P(Z ≤ s)`. -/
lemma ra_k_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (s y : ℝ) :
    ∫ ω, max 0 (s - Z ω) ∂P + (y - s) * (P {ω | Z ω ≤ s}).toReal
      ≤ ∫ ω, max 0 (y - Z ω) ∂P := by
  have hms : MeasurableSet {ω | Z ω ≤ s} := measurableSet_le hZ measurable_const
  have hI : Integrable (fun ω => ({ω | Z ω ≤ s} : Set Ω).indicator (fun _ => y - s) ω) P :=
    (integrable_const _).indicator hms
  have hpt : ∀ ω, max 0 (s - Z ω) + ({ω | Z ω ≤ s} : Set Ω).indicator (fun _ => y - s) ω
      ≤ max 0 (y - Z ω) := by
    intro ω
    by_cases hω : Z ω ≤ s
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ s} from hω),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - Z ω)]
      have := le_max_right 0 (y - Z ω)
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ s} from hω), add_zero]
      push Not at hω
      rw [max_eq_left (by linarith : s - Z ω ≤ 0)]
      exact le_max_left _ _
  have hmono : ∫ ω, (max 0 (s - Z ω) + ({ω | Z ω ≤ s} : Set Ω).indicator (fun _ => y - s) ω) ∂P
      ≤ ∫ ω, max 0 (y - Z ω) ∂P :=
    integral_mono ((ra_int_pos P Z hZ hZ0 s).add hI) (ra_int_pos P Z hZ hZ0 y) hpt
  rw [integral_add (ra_int_pos P Z hZ hZ0 s) hI, integral_indicator_const _ hms, smul_eq_mul,
    measureReal_def] at hmono
  have e : (P {ω | Z ω ≤ s}).toReal * (y - s) = (y - s) * (P {ω | Z ω ≤ s}).toReal :=
    mul_comm _ _
  linarith

/-- Right limits of `P(Z ≤ s + ε)`. -/
lemma ra_right_lim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (s : ℝ) :
    Tendsto (fun ε => (P {ω | Z ω ≤ s + ε}).toReal) (𝓝[>] 0) (𝓝 (P {ω | Z ω ≤ s}).toReal) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) hZ.aemeasurable
  have hcdf : ∀ x, cdf (P.map Z) x = (P {ω | Z ω ≤ x}).toReal := by
    intro x
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hZ measurableSet_Iic]
    rfl
  have hrc : ContinuousWithinAt (cdf (P.map Z)) (Set.Ici s) s := (cdf (P.map Z)).right_continuous s
  have hmap : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => s + ε) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ici]
      have : (0 : ℝ) < ε := hε
      linarith
  have := hrc.tendsto.comp hmap
  rw [hcdf s] at this
  refine this.congr (fun ε => ?_)
  simp only [Function.comp]
  rw [hcdf]

/-- The abstract argument: a function with a nondecreasing, right-continuous subgradient
`a - p` is minimized on `[0, ∞)` by `s₀ = inf {s ≥ 0 : a(s) ≥ p}`, its smallest minimizer. -/
lemma ra_core (p M : ℝ) (φ a : ℝ → ℝ) (hsub : ∀ s y, φ s + (y - s) * (a s - p) ≤ φ y)
    (hmono : Monotone a) (haM : ∀ s, a s - p ≤ M) (hM : 0 ≤ M)
    (hne : ∃ s, 0 ≤ s ∧ p ≤ a s)
    (hrc : ∀ s, Tendsto (fun ε => a (s + ε)) (𝓝[>] 0) (𝓝 (a s)))
    (s₀ : ℝ) (hs₀ : s₀ = sInf {s | 0 ≤ s ∧ p ≤ a s}) :
    0 ≤ s₀ ∧ p ≤ a s₀ ∧ (∀ s, 0 ≤ s → φ s₀ ≤ φ s) ∧
      (∀ s, 0 ≤ s → φ s ≤ φ s₀ → s₀ ≤ s) := by
  obtain ⟨s1, hs1⟩ := hne
  have hbdd : BddBelow {s | 0 ≤ s ∧ p ≤ a s} := ⟨0, fun s hs => hs.1⟩
  have hnonempty : {s | 0 ≤ s ∧ p ≤ a s}.Nonempty := ⟨s1, hs1⟩
  have h0 : 0 ≤ s₀ := by rw [hs₀]; exact Real.sInf_nonneg (fun s hs => hs.1)
  have habove : ∀ s, s₀ < s → p ≤ a s := by
    intro s hs
    rw [hs₀] at hs
    obtain ⟨b, hb, hbs⟩ := exists_lt_of_csInf_lt hnonempty hs
    exact hb.2.trans (hmono hbs.le)
  have hbelow : ∀ s, 0 ≤ s → s < s₀ → a s < p := by
    intro s hs hss
    by_contra hcon
    push Not at hcon
    have : s₀ ≤ s := by rw [hs₀]; exact csInf_le hbdd ⟨hs, hcon⟩
    linarith
  have hat : p ≤ a s₀ := by
    refine ge_of_tendsto (hrc s₀) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact habove _ (by have : (0 : ℝ) < ε := hε; linarith)
  have hmin : ∀ s, 0 ≤ s → φ s₀ ≤ φ s := by
    intro s hs
    rcases le_or_gt s₀ s with hle | hlt
    · have h1 := hsub s₀ s
      have h2 : 0 ≤ (s - s₀) * (a s₀ - p) := mul_nonneg (by linarith) (by linarith)
      linarith
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ : 0 < ε / (M + 1) := by positivity
      set s' := max s (s₀ - ε / (M + 1)) with hs'
      have hs's : s ≤ s' := le_max_left _ _
      have hs'lt : s' < s₀ := max_lt hlt (by linarith)
      have hs'0 : 0 ≤ s' := hs.trans hs's
      have hd : s₀ - s' ≤ ε / (M + 1) := by
        have := le_max_right s (s₀ - ε / (M + 1)); linarith
      have h1 := hsub s' s
      have h2 : 0 ≤ (s - s') * (a s' - p) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hbelow s' hs'0 hs'lt])
      have h3 := hsub s₀ s'
      have h4 : (s₀ - s') * (a s₀ - p) ≤ ε := by
        calc (s₀ - s') * (a s₀ - p) ≤ (ε / (M + 1)) * M :=
              mul_le_mul hd (haM s₀) (by linarith) hδ.le
          _ ≤ ε := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
              nlinarith
      have e : (s' - s₀) * (a s₀ - p) = -((s₀ - s') * (a s₀ - p)) := by ring
      linarith
  refine ⟨h0, hat, hmin, fun s hs hφ => ?_⟩
  by_contra hcon
  push Not at hcon
  have hs'0 : 0 ≤ (s + s₀) / 2 := by linarith
  have hneg := hbelow ((s + s₀) / 2) hs'0 (by linarith)
  have h1 := hsub ((s + s₀) / 2) s
  have h2 : 0 < (s - (s + s₀) / 2) * (a ((s + s₀) / 2) - p) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h3 := hmin ((s + s₀) / 2) hs'0
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p c : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hc : 0 ≤ c) (S : DemandEnv μ) (s₀ : ℝ)
    (hs₀ : s₀ = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    s₀ ∈ Set.Icc 0 (nvTarget μ h p) ∧
    (∀ s, 0 ≤ s → mismatch μ h p s₀ + c * ∫ ω, max 0 (s₀ - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P ≤
        mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) ∧
    (∀ s, 0 ≤ s → mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P ≤
        mismatch μ h p s₀ + c * ∫ ω, max 0 (s₀ - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P → s₀ ≤ s) ∧
    (m = 1 → s₀ = nvTarget μ (h + c) p) := by
  have hZ : Measurable (fun ω => ∑ j ∈ Finset.range m, S.D j ω) :=
    Finset.measurable_sum _ (fun j _ => ra_D_meas S j)
  have hZ0 : ∀ᵐ ω ∂S.P, 0 ≤ ∑ j ∈ Finset.range m, S.D j ω := by
    filter_upwards [ra_demand_nonneg hμ S] with ω hω
    exact Finset.sum_nonneg (fun j _ => hω j)
  have hsub : ∀ s y : ℝ,
      (mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) +
        (y - s) * (((p + h) * (μ (Set.Iic s)).toReal +
          c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) - p)
      ≤ mismatch μ h p y + c * ∫ ω, max 0 (y - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P := by
    intro s y
    have h1 := ra_g_sub μ hint h p hh.le hp.le s y
    have h2 := ra_k_sub S.P _ hZ hZ0 s y
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have e : (y - s) * (((p + h) * (μ (Set.Iic s)).toReal +
          c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) - p)
        = (y - s) * ((p + h) * (μ (Set.Iic s)).toReal - p) +
          c * ((y - s) * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) := by ring
    have e2 : c * (∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P +
          (y - s) * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal)
        = c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P +
          c * ((y - s) * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) := by ring
    linarith
  have hmono : Monotone (fun s : ℝ => (p + h) * (μ (Set.Iic s)).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) := by
    intro s t hst
    have h1 : (μ (Set.Iic s)).toReal ≤ (μ (Set.Iic t)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 hst))
    have h2 : (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal ≤
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ t}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun ω hω => by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith))
    simp only
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p + h)
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have haM : ∀ s : ℝ, ((p + h) * (μ (Set.Iic s)).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) - p ≤ h + c := by
    intro s
    have h1 : (μ (Set.Iic s)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h2 : (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p + h)
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  have hzmem : p ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ nvTarget μ h p}).toReal := by
    have hF := ra_cdf_ge μ h p hh hp
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ p + h)
    have h2 : 0 ≤ c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ nvTarget μ h p}).toReal :=
      mul_nonneg hc ENNReal.toReal_nonneg
    linarith
  have hrc : ∀ s : ℝ, Tendsto (fun ε => (p + h) * (μ (Set.Iic (s + ε))).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s + ε}).toReal) (𝓝[>] 0)
      (𝓝 ((p + h) * (μ (Set.Iic s)).toReal +
        c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal)) := by
    intro s
    have hF : Tendsto (fun ε => (μ (Set.Iic (s + ε))).toReal) (𝓝[>] 0)
        (𝓝 (μ (Set.Iic s)).toReal) := ra_right_lim μ id measurable_id s
    have hG := ra_right_lim S.P _ hZ s
    exact (hF.const_mul (p + h)).add (hG.const_mul c)
  obtain ⟨h0, -, hmin, hsmall⟩ := ra_core p (h + c)
    (fun s => mismatch μ h p s + c * ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
    (fun s => (p + h) * (μ (Set.Iic s)).toReal +
      c * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal)
    hsub hmono haM (by linarith) ⟨_, hz0, hzmem⟩ hrc s₀ hs₀
  refine ⟨⟨h0, ?_⟩, hmin, hsmall, ?_⟩
  · rw [hs₀]
    exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨hz0, hzmem⟩
  · intro hm1
    subst hm1
    rw [hs₀]
    unfold nvTarget
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, Finset.sum_range_one]
    have hlaw : (S.P {ω | S.D 0 ω ≤ s}).toReal = (μ (Set.Iic s)).toReal := by
      have := Measure.map_apply (μ := S.P) (ra_D_meas S 0) (measurableSet_Iic (a := s))
      rw [S.law 0] at this
      rw [this]
      rfl
    rw [hlaw]
    have hpos : 0 < p + (h + c) := by linarith
    constructor
    · rintro ⟨hs, hle⟩
      refine ⟨hs, ?_⟩
      rw [div_le_iff₀ hpos]
      linarith
    · rintro ⟨hs, hle⟩
      refine ⟨hs, ?_⟩
      rw [div_le_iff₀ hpos] at hle
      linarith
