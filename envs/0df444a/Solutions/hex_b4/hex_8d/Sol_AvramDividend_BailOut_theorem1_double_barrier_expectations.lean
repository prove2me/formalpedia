-- Prove2me | solution 1 for AvramDividend.BailOut.theorem1_double_barrier_expectations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:50.055855+00:00
-- url     : https://prove2.me/submissions/209c886b-7a04-4abc-bef1-56e0b8c3c02b

import Mathlib
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_79.hex_a6.Thm_AvramDividend_Classical_avram_redux11_original_BV_raw_removed_residual_zero_ae
import Theorems.hex_bd.hex_b2.Thm_AvramDividend_Classical_bv_drift_deficit_ae_monotone_all_times
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
import Theorems.hex_dc.hex_38.Thm_AvramDividend_BailOut_VP_Zq_harmonic
import Theorems.hex_e6.hex_b6.Thm_AvramDividend_BailOut_VP_Zbar_harmonic
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Definitions.hex_5f.hex_5e.Def_BailOutT1Iface
import Theorems.hex_63.hex_77.Thm_AvramDividend_BailOut_T1_test_function
import Theorems.hex_98.hex_85.Thm_AvramDividend_BailOut_T1_step_two_sided
import Theorems.hex_36.hex_27.Thm_AvramDividend_BailOut_T1_db_integrable


/-!
# VF module Stieltjes: deterministic facts on `pathMeasure`, `rlim`, `discOn`

All statements are for a nondecreasing path `A : ℝ≥0 → ℝ` with `A 0 = 0`
(no continuity assumption: `pathMeasure` uses the right-continuous version `rlim A`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

/-- `pathExt` of a monotone path starting at `0` is monotone. -/
private lemma vfs_pathExt_monotone {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

private lemma vfs_rightLim_pathExt_neg (A : ℝ≥0 → ℝ) {t : ℝ} (ht : t < 0) :
    Function.rightLim (pathExt A) t = 0 := by
  apply rightLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  simp [pathExt, hs.2]

private lemma vfs_rightLim_pathExt_of_rightCont {A : ℝ≥0 → ℝ}
    (hA : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    Function.rightLim (pathExt A) t = A t.toNNReal := by
  apply rightLim_eq_of_tendsto
  have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[>] t) (𝓝[≥] t.toNNReal) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_le_toNNReal (le_of_lt hs)
  have h2 := (hA t.toNNReal).tendsto.comp h1
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : ¬ s < 0 := by simp only [mem_Ioi] at hs; linarith
  simp [pathExt, this]

/-- The pathMeasure of any path gives no mass to `(-∞, 0)`. -/
private lemma vfs_pathMeasure_Iio_zero (A : ℝ≥0 → ℝ) : pathMeasure A (Iio 0) = 0 := by
  unfold pathMeasure
  split_ifs with h
  · have hbot : Tendsto h.stieltjesFunction atBot (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      rw [Monotone.stieltjesFunction_eq, vfs_rightLim_pathExt_neg A hs]
    rw [h.stieltjesFunction.measure_Iio hbot]
    have : Function.leftLim h.stieltjesFunction 0 = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Monotone.stieltjesFunction_eq, vfs_rightLim_pathExt_neg A hs]
    simp [this]
  · simp

/-- `e^{-qt} = ∫_t^∞ q e^{-qs} ds`, and the affine moments: `∫_0^∞ q e^{-qs}(a + b s) ds = a + b/q`. -/
private lemma vfs_integral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    IntegrableOn (fun s => q * Real.exp (-q * s) * (a + b * s)) (Ioi t) ∧
    ∫ s in Ioi t, q * Real.exp (-q * s) * (a + b * s) =
      Real.exp (-q * t) * (a + b * t + b / q) := by
  set g : ℝ → ℝ := fun s => -(Real.exp (-q * s) * (a + b * s + b / q)) with hg
  have hderiv : ∀ x ∈ Ici t, HasDerivAt g (q * Real.exp (-q * x) * (a + b * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => Real.exp (-q * s)) (Real.exp (-q * x) * (-q)) x := by
      have := ((hasDerivAt_id x).const_mul (-q)).exp
      simpa using this
    have h2 : HasDerivAt (fun s => a + b * s + b / q) b x := by
      have := (((hasDerivAt_id x).const_mul b).const_add a).add_const (b / q)
      simpa using this
    have hqb : q * (b / q) = b := by field_simp
    refine (h1.mul h2).neg.congr_deriv ?_
    linear_combination (Real.exp (-q * x)) * hqb
  have hpos : ∀ x ∈ Ioi t, 0 ≤ q * Real.exp (-q * x) * (a + b * x) := by
    intro x hx
    have : a + b * x ≥ a + b * t := by
      have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
    exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have e1 : Tendsto (fun s : ℝ => s * Real.exp (-q * s)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hq)
      have h2 := this.div_const q
      simp only [zero_div] at h2
      apply h2.congr'
      filter_upwards with s
      simp only [Function.comp, id, pow_one]
      rw [show -(q * s) = -q * s by ring]
      field_simp
    have e2 : Tendsto (fun s : ℝ => Real.exp (-q * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)
      apply this.congr'
      filter_upwards with s
      simp [Function.comp]
    have := ((e2.mul_const (a + b / q)).add (e1.const_mul b)).neg
    simp only [zero_mul, mul_zero, add_zero, neg_zero] at this
    apply this.congr'
    filter_upwards with s
    simp only [hg]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp [hg]

private lemma lvfs_integral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (q * Real.exp (-q * s) * (a + b * s)) =
      ENNReal.ofReal (Real.exp (-q * t) * (a + b * t + b / q)) := by
  obtain ⟨hi, he⟩ := vfs_integral_Ioi_affine_exp hq a b t ha hb
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have : a + b * x ≥ a + b * t := by
    have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
  show 0 ≤ q * Real.exp (-q * x) * (a + b * x)
  exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)

/-- Discounted Stieltjes integral as a Lebesgue integral: if `F` vanishes on `(-∞,0)`, then
`∫ e^{-qt} dF(t) = ∫_0^∞ q e^{-qs} F(s) ds`. -/
private theorem vfs_lintegral_exp_stieltjes (F : StieltjesFunction ℝ) (hF : ∀ t < 0, F t = 0)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂F.measure =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (q * Real.exp (-q * s) * F s) := by
  have hbot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    rw [hF s hs]
  have hleft0 : ∀ s ≤ 0, Function.leftLim F s = 0 := by
    intro s hs
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hF u (lt_of_lt_of_le hu hs)]
  have hIio : F.measure (Iio 0) = 0 := by
    rw [F.measure_Iio hbot, hleft0 0 le_rfl]; simp
  have hFnn : ∀ s, 0 ≤ F s := by
    intro s
    rcases lt_or_ge s 0 with h | h
    · rw [hF s h]
    · calc (0 : ℝ) = F (-1) := (hF (-1) (by norm_num)).symm
        _ ≤ F s := F.mono (by linarith)
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (q * Real.exp (-q * s)) with hgdef
  have hgm : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  -- step 1: rewrite e^{-qt} for t ≥ 0
  have hstep1 : ∀ᵐ t ∂F.measure, ENNReal.ofReal (Real.exp (-q * t)) =
      ∫⁻ s, (if t < s then g s else 0) := by
    have hae : ∀ᵐ t ∂F.measure, 0 ≤ t := by
      rw [ae_iff]; convert hIio using 2; ext; simp
    filter_upwards [hae] with t ht
    have h1 := lvfs_integral_Ioi_affine_exp hq 1 0 t (by simp) le_rfl
    simp only [mul_one, zero_mul, add_zero, zero_div] at h1
    rw [← h1]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : t < s
    · simp [hs, indicator, hgdef]
    · simp [hs, indicator]
  rw [lintegral_congr_ae hstep1]
  have hmeas : Measurable (Function.uncurry fun (t s : ℝ) => if t < s then g s else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hgm.comp measurable_snd
    · exact measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ s, ∫⁻ t, (if t < s then g s else 0) ∂F.measure =
      g s * ENNReal.ofReal (Function.leftLim F s) := by
    intro s
    have : (fun t => if t < s then g s else 0) = (Iio s).indicator (fun _ => g s) := by
      funext t; simp [indicator]
    rw [this, lintegral_indicator_const measurableSet_Iio, F.measure_Iio hbot]
    simp
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hcount : ∀ᵐ s ∂(volume : Measure ℝ), Function.leftLim F s = F s := by
    have := F.countable_leftLim_ne.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [hcount] with s hs
  by_cases h0 : 0 < s
  · simp only [indicator, mem_Ioi, h0, if_true, hgdef, hs]
    rw [← ENNReal.ofReal_mul (by positivity)]
  · simp only [indicator, mem_Ioi, h0, if_false]
    rw [hleft0 s (not_lt.mp h0)]; simp


variable {A : ℝ≥0 → ℝ}

private lemma vfs_pathExt_nonneg (hA : Monotone A) (hA0 : A 0 = 0) (t : ℝ) : 0 ≤ pathExt A t := by
  unfold pathExt
  split_ifs
  · exact le_rfl
  · rw [← hA0]; exact hA bot_le

private lemma vfs_stieltjes_eq (hA : Monotone A) (hA0 : A 0 = 0) :
    ((vfs_pathExt_monotone hA hA0).stieltjesFunction : ℝ → ℝ) = rlim A := by
  funext t
  rw [Monotone.stieltjesFunction_eq]
  rfl

private lemma vfs_pathMeasure_eq (hA : Monotone A) (hA0 : A 0 = 0) :
    pathMeasure A = (vfs_pathExt_monotone hA hA0).stieltjesFunction.measure := by
  unfold pathMeasure
  rw [dif_pos (vfs_pathExt_monotone hA hA0)]

private lemma vfs_leftLim_zero (hA : Monotone A) (hA0 : A 0 = 0) :
    Function.leftLim ((vfs_pathExt_monotone hA hA0).stieltjesFunction : ℝ → ℝ) 0 = 0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [vfs_stieltjes_eq hA hA0]
  exact (vfs_rightLim_pathExt_neg A hs).symm

/-- `rlim A` is nondecreasing, nonnegative, and dominates `A` on `[0,∞)`. -/
theorem rlim_basic (hA : Monotone A) (hA0 : A 0 = 0) :
    Monotone (rlim A) ∧ (∀ t : ℝ, 0 ≤ rlim A t) ∧ (∀ t : ℝ, t < 0 → rlim A t = 0) ∧
      (∀ t : ℝ≥0, A t ≤ rlim A t) := by
  have hm := vfs_pathExt_monotone hA hA0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← vfs_stieltjes_eq hA hA0]; exact hm.stieltjesFunction.mono
  · intro t
    exact (vfs_pathExt_nonneg hA hA0 t).trans (hm.le_rightLim le_rfl)
  · intro t ht; exact vfs_rightLim_pathExt_neg A ht
  · intro t
    have h1 : pathExt A (t : ℝ) = A t := by
      simp [pathExt]
    rw [← h1]
    exact hm.le_rightLim le_rfl

/-- `rlim A` is right-continuous at every `t ≥ 0`. -/
theorem rlim_rightCont (hA : Monotone A) (hA0 : A 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (rlim A) (Ici t) t := by
  rw [← vfs_stieltjes_eq hA hA0]
  exact (vfs_pathExt_monotone hA hA0).stieltjesFunction.right_continuous t

/-- For a right-continuous path, `rlim A t = A t` (`t ≥ 0`). -/
theorem rlim_of_rightCont (hA : Monotone A) (hA0 : A 0 = 0)
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) (t : ℝ≥0) :
    rlim A t = A t := by
  unfold rlim
  have h := vfs_rightLim_pathExt_of_rightCont hrc t.coe_nonneg
  rw [Real.toNNReal_coe] at h
  exact h

/-- The Stieltjes measure lives on `[0,∞)` and charges `[0,t]` with `A_{t+}` and `(s,t]` with
`A_{t+} - A_{s+}`. -/
theorem pathMeasure_basic (hA : Monotone A) (hA0 : A 0 = 0) :
    pathMeasure A (Iio 0) = 0 ∧
      (∀ t : ℝ, 0 ≤ t → pathMeasure A (Icc 0 t) = ENNReal.ofReal (rlim A t)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → pathMeasure A (Ioc s t) = ENNReal.ofReal (rlim A t - rlim A s)) ∧
      pathMeasure A {0} = ENNReal.ofReal (rlim A 0) ∧
      IsLocallyFiniteMeasure (pathMeasure A) := by
  have hE := vfs_stieltjes_eq hA hA0
  have hL := vfs_leftLim_zero hA hA0
  rw [vfs_pathMeasure_eq hA hA0]
  refine ⟨?_, ?_, ?_, ?_, inferInstance⟩
  · rw [← vfs_pathMeasure_eq hA hA0]; exact vfs_pathMeasure_Iio_zero A
  · intro t _
    rw [StieltjesFunction.measure_Icc, hL, hE, sub_zero]
  · intro s t _ _
    rw [StieltjesFunction.measure_Ioc, hE]
  · rw [StieltjesFunction.measure_singleton, hL, hE, sub_zero]

/-- Splitting the discounted integral at a time `s ≥ 0`, and additivity over adjacent cells. -/
theorem discOn_split (hA : Monotone A) (hA0 : A 0 = 0) (q : ℝ) :
    (∀ s : ℝ, 0 ≤ s → discountedIntegral q A = discOn q A {0} + discOn q A (Ioc 0 s) +
        discOn q A (Ioi s)) ∧
      (∀ a b c : ℝ, a ≤ b → b ≤ c → discOn q A (Ioc a c) = discOn q A (Ioc a b) + discOn q A (Ioc b c)) ∧
      discOn q A {0} = ENNReal.ofReal (rlim A 0) := by
  obtain ⟨hIio, -, -, h0, -⟩ := pathMeasure_basic hA hA0
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    unfold discountedIntegral discOn
    have hrestr : (pathMeasure A).restrict (Ici 0) = pathMeasure A := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      convert hIio using 2
      ext t; simp
    have hU : Ici (0:ℝ) = ({0} ∪ Ioc 0 s) ∪ Ioi s := by
      ext t; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioc, mem_Ioi]
      constructor
      · intro ht
        rcases eq_or_lt_of_le ht with h | h
        · left; left; exact h.symm
        · rcases le_or_gt t s with h' | h'
          · left; right; exact ⟨h, h'⟩
          · right; exact h'
      · rintro ((h | h) | h)
        · rw [h]
        · exact h.1.le
        · exact hs.trans h.le
    conv_lhs => rw [← hrestr, hU]
    rw [lintegral_union measurableSet_Ioi, lintegral_union measurableSet_Ioc]
    · rw [Set.disjoint_singleton_left]; simp
    · rw [Set.disjoint_left]
      rintro t (h | h) h'
      · rw [mem_singleton_iff] at h; rw [h, mem_Ioi] at h'; linarith
      · exact absurd h'  (not_lt.mpr h.2)
  · intro a b c hab hbc
    unfold discOn
    rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc]
    rw [Set.disjoint_left]
    intro t h h'
    exact absurd h'.1 (not_lt.mpr h.2)
  · unfold discOn
    rw [lintegral_singleton, h0]
    simp

/-- Discounted mass of a cell `(s,t]`: between `e^{-qt}ΔA` and `e^{-qs}ΔA` (for `q ≥ 0`). -/
theorem discOn_cell (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 ≤ q) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ENNReal.ofReal (Real.exp (-q * t) * (rlim A t - rlim A s)) ≤ discOn q A (Ioc s t) ∧
      discOn q A (Ioc s t) ≤ ENNReal.ofReal (Real.exp (-q * s) * (rlim A t - rlim A s)) := by
  obtain ⟨-, -, hIoc, -, -⟩ := pathMeasure_basic hA hA0
  have hμ := hIoc s t hs hst
  unfold discOn
  constructor
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hμ, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hu.2]
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hμ, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hu.1]

/-- Tail formula (Tonelli): `∫_{(s,∞)} e^{-qu} dA_u = ∫_s^∞ q e^{-qv} (A_{v+} - A_{s+}) dv`. -/
theorem discOn_tail (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 < q) (s : ℝ) (hs : 0 ≤ s) :
    discOn q A (Ioi s) =
      ∫⁻ v in Ioi s, ENNReal.ofReal (q * Real.exp (-q * v) * (rlim A v - rlim A s)) := by
  have hm := vfs_pathExt_monotone hA hA0
  set F := hm.stieltjesFunction with hFdef
  have hE : (F : ℝ → ℝ) = rlim A := vfs_stieltjes_eq hA hA0
  unfold discOn
  rw [vfs_pathMeasure_eq hA hA0]
  rw [← hFdef]
  set g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (q * Real.exp (-q * v)) with hgdef
  have hgm : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hstep1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-q * t)) =
      ∫⁻ v, (if t < v then g v else 0) := by
    intro t
    have h1 := lvfs_integral_Ioi_affine_exp hq 1 0 t (by simp) le_rfl
    simp only [mul_one, zero_mul, add_zero, zero_div] at h1
    rw [← h1, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro v
    by_cases hv : t < v
    · simp [hv, indicator, hgdef]
    · simp [hv, indicator]
  simp_rw [hstep1]
  have hmeas : Measurable (Function.uncurry fun (t v : ℝ) => if t < v then g v else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hgm.comp measurable_snd
    · exact measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ v, ∫⁻ t, (if t < v then g v else 0) ∂(F.measure.restrict (Ioi s)) =
      g v * F.measure (Ioo s v) := by
    intro v
    have : (fun t => if t < v then g v else 0) = (Iio v).indicator (fun _ => g v) := by
      funext t; simp [indicator]
    rw [this, lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    congr 2
    ext t; simp [and_comm]
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hcount : ∀ᵐ v ∂(volume : Measure ℝ), Function.leftLim F v = F v := by
    have := F.countable_leftLim_ne.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [hcount] with v hv
  by_cases hsv : s < v
  · simp only [indicator, mem_Ioi, hsv, if_true, hgdef]
    rw [StieltjesFunction.measure_Ioo, hv, hE, ← ENNReal.ofReal_mul (by positivity)]
  · simp only [indicator, mem_Ioi, hsv, if_false]
    rw [Set.Ioo_eq_empty (by simpa using hsv)]
    simp

/-- Pathwise measurability: for an adapted family of nondecreasing paths and a right-continuous
filtration, `ω ↦ A_{t+}(ω)` is `𝓕_t`-measurable. -/
theorem rlim_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (B : ℝ≥0 → Ω → ℝ) (hmono : ∀ ω, Monotone (fun t => B t ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hadapt : Adapted 𝓕 B) (hrc : 𝓕.IsRightContinuous) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => rlim (fun s => B s ω) t) := by
  -- measurability with respect to every `𝓕 u`, `u > t`
  have hu : ∀ u : ℝ≥0, t < u → Measurable[𝓕 u] (fun ω => rlim (fun s => B s ω) t) := by
    intro u htu
    have htu' : (t : ℝ) < u := htu
    set sq : ℕ → ℝ := fun n => (t : ℝ) + ((u : ℝ) - t) / (n + 2) with hsq
    have hpos : ∀ n : ℕ, 0 < ((u : ℝ) - t) / (n + 2) := fun n => by
      apply div_pos (by linarith); positivity
    have hle : ∀ n : ℕ, sq n ≤ u := by
      intro n
      have h2 : ((u : ℝ) - t) / (n + 2) ≤ (u : ℝ) - t := by
        apply div_le_self (by linarith)
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [hsq]; linarith
    have hsq_t : Tendsto sq atTop (𝓝[>] (t : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Tendsto (fun n : ℕ => ((u : ℝ) - t) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        have := h0.const_add (t : ℝ)
        simpa [hsq] using this
      · exact Eventually.of_forall fun n => by
          simp only [mem_Ioi, hsq]; linarith [hpos n]
    have hmeas_n : ∀ n : ℕ, Measurable[𝓕 u] (fun ω => pathExt (fun s => B s ω) (sq n)) := by
      intro n
      have hnn : ¬ sq n < 0 := by
        simp only [hsq, not_lt]; linarith [hpos n, t.2]
      have : (fun ω => pathExt (fun s => B s ω) (sq n)) = fun ω => B (sq n).toNNReal ω := by
        funext ω; simp [pathExt, hnn]
      rw [this]
      have hle' : (sq n).toNNReal ≤ u := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hle n
      exact (hadapt _).mono (𝓕.mono hle') le_rfl
    refine @measurable_of_tendsto_metrizable Ω ℝ (𝓕 u) _ _ _ _ _ _ hmeas_n ?_
    rw [tendsto_pi_nhds]
    intro ω
    have hm := vfs_pathExt_monotone (hmono ω) (hB0 ω)
    exact (hm.tendsto_rightLim (t : ℝ)).comp hsq_t
  -- right continuity of the filtration
  intro S hS
  apply hrc.RC t
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  rw [MeasurableSpace.measurableSet_iInf]
  intro u
  rw [MeasurableSpace.measurableSet_iInf]
  intro htu
  exact hu u htu hS

end AvramDividend.BailOut.VF



/-!
# T1 module Path (deterministic): pathwise limit of the grid remainder sum

Setting: deterministic càdlàg `X` with `X_0 = 0`; `L, R` nondecreasing, `L_0 = R_0 = 0`,
`L` left-continuous, `R` right-continuous; the two-sided Skorokhod conditions on `[0, a]`
(the `ω`-wise content of `IsDoubleBarrier`): `x + X_t - L_t + R_t ∈ [0,a]` for `t > 0`,
`V_t := Vpath ∈ [0,a]` for `t ≥ 0`, `dL` carried by `{V = a}`, `dR` by `{V = 0}`; no initial
lump sum (`L_{0+} = 0`). For `g ∈ C¹(ℝ)`:
`∑_{j<n} e^{-q t_{j+1}} [g(V_{t_{j+1}}) - g(V_{t_j} + ΔX_j)] → -g'(a) ∫_{[0,T]} e^{-qt}dL
   + ∫_{[0,T]} e^{-qu} ρ_g(ΔR_u) dR_u`.

Proof sketch.
* `L` is continuous on `(0, ∞)`: an atom of `dL` at `t > 0` lies in `{V_t = a}`, and
  `x + X_t - L_t + R_t = V_t + (L_{t+} - L_t) ≤ a` forces `L_{t+} = L_t`; with `L_{0+} = 0`,
  `L` is uniformly continuous on `[0, T+1]`.
* At a jump time `u` of `R`: `V_u = 0` and (`L` continuous at `u`) `V_{u-} + ΔX_u = -ΔR_u`.
* Fix `γ ∈ (0, a/4)`. `X` has finitely many jumps of size `> γ` in `[0, T]`; for `n` large they
  lie in distinct cells and every other cell has oscillation `≤ 2γ` (càdlàg modulus).
  In a small cell with oscillation `< a`, `L` and `R` cannot both increase (between a point of
  `{V = a}` and a later point of `{V = 0}` the path `X` would have to drop by `a`).
  - cell where only `L` moves: both `V_{t_{j+1}}` and `V_{t_j} + ΔX_j = V_{t_{j+1}} + ΔL_j`
    are within `2γ` of `a` (`V` hits `a` in the cell), so the cell term is
    `-g'(a) ΔL_j + O(ω_{g'}(a, 2γ) ΔL_j)`;
  - cell where only `R` moves: both points are within `4γ` of `0`, term
    `g'(0) ΔR_j + O(ω_{g'}(0, 4γ) ΔR_j)`; small jumps of `R` there have
    `|ρ_g(ΔR_u) - g'(0)| ≤ ω_{g'}(0, γ)`;
  - the finitely many big-jump cells: the term tends to `e^{-qu}(g(V_u) - g(V_{u-} + ΔX_u))`,
    which is `e^{-qu}(g(0) - g(-ΔR_u)) = e^{-qu} ρ_g(ΔR_u) ΔR_u` if `R` jumps at `u`, else `0`.
* Riemann–Stieltjes: `∑_j e^{-q t_{j+1}} ΔA_j → ∫_{(0,T]} e^{-qt} dA` (cf. `VF.discOn_cell`).
* Let `n → ∞`, then `γ → 0` (errors `≤ ω(γ)(L_T + R_T)`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.PathAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

/-! ### Generic real-analysis lemmas -/

/-- slope of a `C¹` function along shrinking increments converges to the derivative -/
lemma slope_tendsto {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (b : ℝ) (y h : ℕ → ℝ)
    (hy : Tendsto y atTop (𝓝 b)) (hh : Tendsto h atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < h n) :
    Tendsto (fun n => (g (y n + h n) - g (y n)) / h n) atTop (𝓝 (deriv g b)) := by
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hmv : ∀ n, 0 < h n → ∃ c ∈ Ioo (y n) (y n + h n),
      deriv g c = (g (y n + h n) - g (y n)) / h n := by
    intro n hn
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g (show y n < y n + h n by linarith)
      hg.continuous.continuousOn (hdiff.differentiableOn)
    refine ⟨c, hc, ?_⟩
    rw [hce]; congr 1; ring
  classical
  let c : ℕ → ℝ := fun n => if hn : 0 < h n then Classical.choose (hmv n hn) else y n
  have hc1 : ∀ n, 0 < h n → c n ∈ Ioo (y n) (y n + h n) ∧
      deriv g (c n) = (g (y n + h n) - g (y n)) / h n := by
    intro n hn
    simp only [c, dif_pos hn]
    exact Classical.choose_spec (hmv n hn)
  have hct : Tendsto c atTop (𝓝 b) := by
    have hyh : Tendsto (fun n => y n + h n) atTop (𝓝 b) := by simpa using hy.add hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hy hyh ?_ ?_
    · filter_upwards [hpos] with n hn using (hc1 n hn).1.1.le
    · filter_upwards [hpos] with n hn using (hc1 n hn).1.2.le
  have := (hdc.tendsto b).comp hct
  refine this.congr' ?_
  filter_upwards [hpos] with n hn using (hc1 n hn).2

/-- increments of a monotone, right-continuous (at `u`) function over cells shrinking to `u` -/
lemma incr_tendsto {ρ : ℝ → ℝ} (hρ : Monotone ρ) (u : ℝ) (hrc : ContinuousWithinAt ρ (Ici u) u)
    (s e : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 u))
    (hse : ∀ᶠ n in atTop, s n < u ∧ u ≤ e n) :
    Tendsto (fun n => ρ (e n) - ρ (s n)) atTop (𝓝 (ρ u - Function.leftLim ρ u)) := by
  have h1 : Tendsto (fun n => ρ (e n)) atTop (𝓝 (ρ u)) := by
    have he' : Tendsto e atTop (𝓝[Ici u] u) :=
      tendsto_nhdsWithin_iff.2 ⟨he, by filter_upwards [hse] with n hn using hn.2⟩
    exact hrc.tendsto.comp he'
  have h2 : Tendsto (fun n => ρ (s n)) atTop (𝓝 (Function.leftLim ρ u)) := by
    have hs' : Tendsto s atTop (𝓝[<] u) :=
      tendsto_nhdsWithin_iff.2 ⟨hs, by filter_upwards [hse] with n hn using hn.1⟩
    exact (hρ.tendsto_leftLim u).comp hs'
  exact h1.sub h2

/-- functions with left limits and right-continuity on `(0,∞)` have countably many
discontinuities there -/
lemma countable_disc (f : ℝ → ℝ) (hll : ∀ u : ℝ, 0 < u → ∃ l, Tendsto f (𝓝[<] u) (𝓝 l))
    (hrc : ∀ u : ℝ, 0 < u → ContinuousWithinAt f (Ici u) u) :
    {u : ℝ | 0 < u ∧ ¬ ContinuousAt f u}.Countable := by
  -- jump sets of size > 3ε are countable
  let good : ℕ → ℚ → Set ℝ := fun k r => {u : ℝ | (r : ℝ) < u ∧ ∃ l, Tendsto f (𝓝[<] u) (𝓝 l) ∧
      3 / ((k : ℝ) + 1) < |f u - l| ∧ ∀ w ∈ Ioo (r : ℝ) u, |f w - l| < 1 / ((k : ℝ) + 1)}
  have hsub : ∀ k r, (good k r).Subsingleton := by
    intro k r
    have key : ∀ u u', u ∈ good k r → u' ∈ good k r → u < u' → False := by
      intro u u' ⟨hru, l, hl, hj, hw⟩ ⟨hru', l', hl', hj', hw'⟩ huu
      set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
      have hε0 : 0 < ε := by positivity
      have h1 : |f u - l'| < ε := hw' u ⟨hru, huu⟩
      have h2 : |l - l'| ≤ ε := by
        have hev : ∀ᶠ w in 𝓝[<] u, |f w - l'| ≤ ε := by
          filter_upwards [Ioo_mem_nhdsLT hru] with w hw0
          exact (hw' w ⟨hw0.1, hw0.2.trans huu⟩).le
        have ht : Tendsto (fun w => |f w - l'|) (𝓝[<] u) (𝓝 (|l - l'|)) :=
          ((hl.sub_const l').abs)
        exact le_of_tendsto ht hev
      have h3 : |f u - l| ≤ |f u - l'| + |l - l'| := by
        calc |f u - l| = |(f u - l') - (l - l')| := by ring_nf
          _ ≤ |f u - l'| + |l - l'| := abs_sub _ _
      have : 3 / ((k : ℝ) + 1) = 3 * ε := by rw [hε]; ring
      linarith
    intro u hu u' hu'
    rcases lt_trichotomy u u' with h | h | h
    · exact (key u u' hu hu' h).elim
    · exact h
    · exact (key u' u hu' hu h).elim
  have hcov : {u : ℝ | 0 < u ∧ ¬ ContinuousAt f u} ⊆ ⋃ k : ℕ, ⋃ r : ℚ, good k r := by
    intro u ⟨hu, hnc⟩
    obtain ⟨l, hl⟩ := hll u hu
    have hne : f u ≠ l := by
      intro heq
      apply hnc
      rw [continuousAt_iff_continuous_left'_right']
      refine ⟨?_, (hrc u hu).mono Ioi_subset_Ici_self⟩
      show Tendsto f (𝓝[<] u) (𝓝 (f u))
      rw [heq]; exact hl
    have hpos : 0 < |f u - l| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < |f u - l| / 3 by positivity)
    have hk' : 3 / ((k : ℝ) + 1) < |f u - l| := by
      have : 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) := by ring
      linarith
    have hev : ∀ᶠ w in 𝓝[<] u, |f w - l| < 1 / ((k : ℝ) + 1) := by
      have := (hl.sub_const l).abs
      simp only [sub_self, abs_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨b, hbu, hb⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show b < u from hbu)
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨r, hr2, l, hl, hk', fun w hw => hb ⟨hr1.trans hw.1, hw.2⟩⟩⟩
  refine Set.Countable.mono hcov ?_
  exact Set.countable_iUnion fun k => Set.countable_iUnion fun r => (hsub k r).countable


/-! ### Grid combinatorics -/

lemma tg_nonneg {T : ℝ} (hT : 0 < T) (n j : ℕ) : 0 ≤ tg T n j := by
  unfold tg; positivity

lemma tg_mono {T : ℝ} (hT : 0 < T) (n j : ℕ) : tg T n j ≤ tg T n (j + 1) := by
  unfold tg
  have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  gcongr

lemma tg_le_T {T : ℝ} (hT : 0 < T) {n j : ℕ} (hj : j < n) : tg T n (j + 1) ≤ T := by
  unfold tg
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
  rw [div_le_iff₀ hn]
  nlinarith

lemma tg_succ_sub (T : ℝ) (n j : ℕ) : tg T n (j + 1) - tg T n j = T / n := by
  unfold tg; push_cast; ring

lemma pos_of_mem_cell {T u : ℝ} {n j : ℕ} (hu : u ∈ Ioc (tg T n j) (tg T n (j + 1))) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp only [tg, h, Nat.cast_zero, div_zero, mem_Ioc] at hu
    linarith [hu.1, hu.2]
  · exact h

lemma mem_cell_iff {T u : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    u ∈ Ioc (tg T n j) (tg T n (j + 1)) ↔ (j : ℝ) < u * n / T ∧ u * n / T ≤ (j : ℝ) + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tg
  simp only [mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hn'] at h1
    rw [le_div_iff₀ hn'] at h2
    exact ⟨by rw [lt_div_iff₀ hT]; linarith, by rw [div_le_iff₀ hT]; linarith⟩
  · rintro ⟨h1, h2⟩
    rw [lt_div_iff₀ hT] at h1
    rw [div_le_iff₀ hT] at h2
    exact ⟨by rw [div_lt_iff₀ hn']; linarith, by rw [le_div_iff₀ hn']; linarith⟩

lemma cell_unique {T u : ℝ} (hT : 0 < T) {n j j' : ℕ} (hj : u ∈ Ioc (tg T n j) (tg T n (j + 1)))
    (hj' : u ∈ Ioc (tg T n j') (tg T n (j' + 1))) : j = j' := by
  have hn := pos_of_mem_cell hj
  rw [mem_cell_iff hT hn] at hj hj'
  have h1 : (j : ℝ) < (j' : ℝ) + 1 := by linarith [hj.1, hj'.2]
  have h2 : (j' : ℝ) < (j : ℝ) + 1 := by linarith [hj'.1, hj.2]
  have h1' : j < j' + 1 := by exact_mod_cast h1
  have h2' : j' < j + 1 := by exact_mod_cast h2
  omega

lemma grid_index {T u : ℝ} (hT : 0 < T) (hu : 0 < u) (huT : u ≤ T) {n : ℕ} (hn : 0 < n) :
    ⌈u * n / T⌉₊ - 1 < n ∧
      u ∈ Ioc (tg T n (⌈u * n / T⌉₊ - 1)) (tg T n (⌈u * n / T⌉₊ - 1 + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < u * n / T := by positivity
  have hyn : u * n / T ≤ n := by rw [div_le_iff₀ hT]; nlinarith
  have hk1 : 0 < ⌈u * n / T⌉₊ := Nat.ceil_pos.2 hy0
  have hkn : ⌈u * n / T⌉₊ ≤ n := Nat.ceil_le.2 hyn
  refine ⟨by omega, ?_⟩
  rw [mem_cell_iff hT hn]
  have hc : ((⌈u * n / T⌉₊ - 1 : ℕ) : ℝ) = (⌈u * n / T⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hc]
  have h1 := Nat.ceil_lt_add_one hy0.le
  have h2 := Nat.le_ceil (u * n / T)
  constructor <;> linarith

/-! ### Transport between `ℝ≥0` and `ℝ`, Stieltjes facts -/

lemma tendsto_toNNReal_left {f : ℝ≥0 → ℝ} {u : ℝ} (hu : 0 < u) {l : ℝ}
    (h : Tendsto f (𝓝[<] u.toNNReal) (𝓝 l)) :
    Tendsto (fun t : ℝ => f t.toNNReal) (𝓝[<] u) (𝓝 l) := by
  have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[<] u) (𝓝[<] u.toNNReal) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_real_toNNReal.tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Real.toNNReal_lt_toNNReal_iff hu).2 hs
  exact h.comp h1

lemma cwa_toNNReal_right {f : ℝ≥0 → ℝ} {u : ℝ}
    (h : ContinuousWithinAt f (Ici u.toNNReal) u.toNNReal) :
    ContinuousWithinAt (fun t : ℝ => f t.toNNReal) (Ici u) u := by
  have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[≥] u) (𝓝[≥] u.toNNReal) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_real_toNNReal.tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_le_toNNReal hs
  exact h.tendsto.comp h1

lemma pe_mono {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

lemma pm_singleton {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) (u : ℝ) :
    pathMeasure A {u} = ENNReal.ofReal (rlim A u - Function.leftLim (rlim A) u) := by
  have hE : ((pe_mono hA h0).stieltjesFunction : ℝ → ℝ) = rlim A := by
    funext t; rw [Monotone.stieltjesFunction_eq]; rfl
  unfold pathMeasure
  rw [dif_pos (pe_mono hA h0), StieltjesFunction.measure_singleton, hE]

lemma leftLim_rightLim {f : ℝ → ℝ} (hf : Monotone f) (u : ℝ) :
    Function.leftLim (Function.rightLim f) u = Function.leftLim f u := by
  apply leftLim_eq_of_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hf.tendsto_leftLim u) tendsto_const_nhds ?_ ?_
  · filter_upwards with t using hf.le_rightLim le_rfl
  · filter_upwards [self_mem_nhdsWithin] with t ht using hf.rightLim_le_leftLim ht

/-! ### The hypotheses of `path_limit`, bundled -/

structure Hyp (x a : ℝ) (X L R : ℝ≥0 → ℝ) : Prop where
  ha : 0 < a
  hXrc : ∀ t : ℝ≥0, ContinuousWithinAt X (Ici t) t
  hXll : ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto X (𝓝[<] t) (𝓝 l)
  hLm : Monotone L
  hRm : Monotone R
  hL0 : L 0 = 0
  hR0 : R 0 = 0
  hLc : ∀ t : ℝ≥0, ContinuousWithinAt L (Iic t) t
  hRc : ∀ t : ℝ≥0, ContinuousWithinAt R (Ici t) t
  hA : ∀ t : ℝ≥0, 0 < t → x + X t - L t + R t ∈ Icc 0 a
  hB : ∀ t : ℝ, 0 ≤ t → Vpath x X L R t ∈ Icc 0 a
  hC : pathMeasure L {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = a}ᶜ = 0
  hD : pathMeasure R {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = 0}ᶜ = 0
  hLr0 : Function.rightLim (pathExt L) 0 = 0

/-- the normalized cell increment ratio -/
noncomputable def QQ (x : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (s e : ℝ) : ℝ :=
  (g (Vpath x X L R e) - g (Vpath x X L R e + (rlim L e - rlim L s) - (rlim R e - rlim R s))) /
    ((rlim L e - rlim L s) + (rlim R e - rlim R s))

/-- the cell mass `ΔL + ΔR` -/
noncomputable def mm (L R : ℝ≥0 → ℝ) (s e : ℝ) : ℝ :=
  (rlim L e - rlim L s) + (rlim R e - rlim R s)

/-- the limiting density -/
noncomputable def FF (x a : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if Vpath x X L R u = a then -deriv g a else jumpRatio g (jumpAt R u)

noncomputable def cc (q x T : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (n j : ℕ) : ℝ :=
  Real.exp (-q * tg T n (j + 1)) * QQ x X L R g (tg T n j) (tg T n (j + 1))

noncomputable def hfun (q x T : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (Ioc (tg T n j) (tg T n (j + 1))).indicator (fun _ => cc q x T X L R g n j) u

noncomputable def Hlim (q x a : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-q * u) * FF x a X L R g u

lemma hfun_eq {q x T : ℝ} (hT : 0 < T) {X L R : ℝ≥0 → ℝ} {g : ℝ → ℝ} {n j : ℕ} (hj : j < n)
    {u : ℝ} (hu : u ∈ Ioc (tg T n j) (tg T n (j + 1))) :
    hfun q x T X L R g n u = cc q x T X L R g n j := by
  unfold hfun
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hu _
  · intro b _ hbj
    apply indicator_of_notMem
    intro hb
    exact hbj (cell_unique hT hb hu)
  · intro hj'; exact absurd (Finset.mem_range.2 hj) hj'

lemma hfun_zero {q x T : ℝ} {X L R : ℝ≥0 → ℝ} {g : ℝ → ℝ} {n : ℕ} {u : ℝ}
    (h : ∀ j < n, u ∉ Ioc (tg T n j) (tg T n (j + 1))) : hfun q x T X L R g n u = 0 := by
  unfold hfun
  exact Finset.sum_eq_zero fun j hj => indicator_of_notMem (h j (Finset.mem_range.1 hj)) _

lemma hfun_meas (q x T : ℝ) (X L R : ℝ≥0 → ℝ) (g : ℝ → ℝ) (n : ℕ) :
    Measurable (hfun q x T X L R g n) := by
  unfold hfun
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_Ioc

section HypFacts

variable {x a : ℝ} {X L R : ℝ≥0 → ℝ}

lemma Hyp.V_eq (H : Hyp x a X L R) {t : ℝ} (ht : 0 ≤ t) :
    Vpath x X L R t = x + X t.toNNReal - rlim L t + rlim R t := by
  have := rlim_of_rightCont H.hRm H.hR0 H.hRc t.toNNReal
  rw [Real.coe_toNNReal _ ht] at this
  rw [this]; rfl

lemma Hyp.leftLim_L (H : Hyp x a X L R) {u : ℝ} (hu : 0 < u) :
    Function.leftLim (rlim L) u = L u.toNNReal := by
  show Function.leftLim (Function.rightLim (pathExt L)) u = _
  rw [leftLim_rightLim (pe_mono H.hLm H.hL0)]
  apply leftLim_eq_of_tendsto
  have h := tendsto_toNNReal_left hu (((H.hLc u.toNNReal).mono Iio_subset_Iic_self).tendsto)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  simp [pathExt, not_lt.2 ht.1.le]

lemma Hyp.jumpL_zero (H : Hyp x a X L R) {u : ℝ} (hu : 0 < u) :
    rlim L u - Function.leftLim (rlim L) u = 0 := by
  rw [H.leftLim_L hu]
  by_contra hne
  have hle : L u.toNNReal ≤ rlim L u := by
    have := (rlim_basic H.hLm H.hL0).2.2.2 u.toNNReal
    rwa [Real.coe_toNNReal _ hu.le] at this
  have hpos : 0 < rlim L u - L u.toNNReal := lt_of_le_of_ne (sub_nonneg.2 hle) (Ne.symm hne)
  have hat : pathMeasure L {u} ≠ 0 := by
    rw [pm_singleton H.hLm H.hL0, H.leftLim_L hu]
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  have hVa : Vpath x X L R u = a := by
    by_contra hV
    apply hat
    refine measure_mono_null ?_ H.hC
    intro t ht
    rw [mem_singleton_iff] at ht
    subst ht
    exact fun h => hV h.2
  have hAu := (H.hA u.toNNReal (Real.toNNReal_pos.2 hu)).2
  rw [H.V_eq hu.le] at hVa
  have hRe := rlim_of_rightCont H.hRm H.hR0 H.hRc u.toNNReal
  rw [Real.coe_toNNReal _ hu.le] at hRe
  rw [hRe] at hVa
  linarith

lemma Hyp.V_zero_of_jumpR (H : Hyp x a X L R) {u : ℝ}
    (hz : 0 < rlim R u - Function.leftLim (rlim R) u) : Vpath x X L R u = 0 := by
  by_contra hV
  have hat : pathMeasure R {u} ≠ 0 := by
    rw [pm_singleton H.hRm H.hR0]; exact (ENNReal.ofReal_pos.2 hz).ne'
  apply hat
  refine measure_mono_null ?_ H.hD
  intro t ht
  rw [mem_singleton_iff] at ht
  subst ht
  exact fun h => hV h.2

lemma Hyp.jumpAt_eq (H : Hyp x a X L R) {u : ℝ} (hu : 0 < u) :
    jumpAt R u = rlim R u - Function.leftLim (rlim R) u := by
  unfold jumpAt
  have h1 : rlim R u = pathExt R u := by
    have := rlim_of_rightCont H.hRm H.hR0 H.hRc u.toNNReal
    rw [Real.coe_toNNReal _ hu.le] at this
    rw [this]; simp [pathExt, not_lt.2 hu.le]
  have h2 : Function.leftLim (rlim R) u = Function.leftLim (pathExt R) u :=
    leftLim_rightLim (pe_mono H.hRm H.hR0) u
  rw [h1, h2]

lemma Hyp.V_rc (H : Hyp x a X L R) {u : ℝ} (hu : 0 ≤ u) :
    ContinuousWithinAt (Vpath x X L R) (Ici u) u := by
  have hX := cwa_toNNReal_right (f := X) (u := u) (H.hXrc u.toNNReal)
  have hL := rlim_rightCont H.hLm H.hL0 u hu
  have hR := rlim_rightCont H.hRm H.hR0 u hu
  have hsum : ContinuousWithinAt (fun t => x + X t.toNNReal - rlim L t + rlim R t) (Ici u) u :=
    ((continuousWithinAt_const.add hX).sub hL).add hR
  exact hsum.congr (fun t ht => H.V_eq (le_trans hu ht)) (H.V_eq hu)

lemma Hyp.V_ll (H : Hyp x a X L R) {u : ℝ} (hu : 0 < u) :
    ∃ l, Tendsto (Vpath x X L R) (𝓝[<] u) (𝓝 l) := by
  obtain ⟨lX, hlX⟩ := H.hXll u.toNNReal (Real.toNNReal_pos.2 hu)
  have hX := tendsto_toNNReal_left hu hlX
  have hL := (rlim_basic H.hLm H.hL0).1.tendsto_leftLim u
  have hR := (rlim_basic H.hRm H.hR0).1.tendsto_leftLim u
  refine ⟨x + lX - Function.leftLim (rlim L) u + Function.leftLim (rlim R) u, ?_⟩
  have hs : Tendsto (fun t => x + X t.toNNReal - rlim L t + rlim R t) (𝓝[<] u)
      (𝓝 (x + lX - Function.leftLim (rlim L) u + Function.leftLim (rlim R) u)) :=
    ((tendsto_const_nhds.add hX).sub hL).add hR
  refine hs.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  exact (H.V_eq ht.1.le).symm

lemma Hyp.R_witness (H : Hyp x a X L R) {s e : ℝ} (hs : 0 ≤ s) (hse : s ≤ e)
    (hpos : rlim R s < rlim R e) : ∃ w ∈ Ioc s e, Vpath x X L R w = 0 := by
  by_contra hno
  push Not at hno
  have hμ := (pathMeasure_basic H.hRm H.hR0).2.2.1 s e hs hse
  have h0 : pathMeasure R (Ioc s e) = 0 := by
    refine measure_mono_null ?_ H.hD
    rintro w hw ⟨-, hw0⟩
    exact hno w hw hw0
  rw [h0] at hμ
  have := ENNReal.ofReal_eq_zero.1 hμ.symm
  linarith

lemma Hyp.L_witness (H : Hyp x a X L R) {s e : ℝ} (hs : 0 ≤ s) (hse : s ≤ e)
    (hpos : rlim L s < rlim L e) : ∃ w ∈ Ioc s e, Vpath x X L R w = a := by
  by_contra hno
  push Not at hno
  have hμ := (pathMeasure_basic H.hLm H.hL0).2.2.1 s e hs hse
  have h0 : pathMeasure L (Ioc s e) = 0 := by
    refine measure_mono_null ?_ H.hC
    rintro w hw ⟨-, hw0⟩
    exact hno w hw hw0
  rw [h0] at hμ
  have := ENNReal.ofReal_eq_zero.1 hμ.symm
  linarith

lemma Hyp.term_eq (H : Hyp x a X L R) (g : ℝ → ℝ) {s e : ℝ} (hs : 0 ≤ s) (hse : s ≤ e) :
    g (Vpath x X L R e) - g (Vpath x X L R s + (X e.toNNReal - X s.toNNReal)) =
      QQ x X L R g s e * mm L R s e := by
  have hLm' := (rlim_basic H.hLm H.hL0).1
  have hRm' := (rlim_basic H.hRm H.hR0).1
  have hid : Vpath x X L R s + (X e.toNNReal - X s.toNNReal) =
      Vpath x X L R e + (rlim L e - rlim L s) - (rlim R e - rlim R s) := by
    rw [H.V_eq hs, H.V_eq (hs.trans hse)]; ring
  rw [hid]
  unfold QQ mm
  by_cases hm : (rlim L e - rlim L s) + (rlim R e - rlim R s) = 0
  · have h1 := sub_nonneg.2 (hLm' hse)
    have h2 := sub_nonneg.2 (hRm' hse)
    have hdL : rlim L e - rlim L s = 0 := by linarith
    have hdR : rlim R e - rlim R s = 0 := by linarith
    rw [hdL, hdR]; simp
  · rw [div_mul_cancel₀ _ hm]

/-- pointwise convergence of the cell ratios -/
lemma Hyp.QQ_tendsto (H : Hyp x a X L R) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {u : ℝ} (hu : 0 < u)
    (hVu : Vpath x X L R u = a ∨ Vpath x X L R u = 0)
    (hcase : 0 < rlim R u - Function.leftLim (rlim R) u ∨ ContinuousAt (Vpath x X L R) u)
    (s e : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 u))
    (hev : ∀ᶠ n in atTop, 0 ≤ s n ∧ s n < u ∧ u ≤ e n ∧ 0 < mm L R (s n) (e n)) :
    Tendsto (fun n => QQ x X L R g (s n) (e n)) atTop (𝓝 (FF x a X L R g u)) := by
  have hse : ∀ᶠ n in atTop, s n < u ∧ u ≤ e n := hev.mono fun n hn => ⟨hn.2.1, hn.2.2.1⟩
  have hLm' := (rlim_basic H.hLm H.hL0).1
  have hRm' := (rlim_basic H.hRm H.hR0).1
  have hdL : Tendsto (fun n => rlim L (e n) - rlim L (s n)) atTop (𝓝 0) := by
    have := incr_tendsto hLm' u (rlim_rightCont H.hLm H.hL0 u hu.le) s e hs he hse
    rwa [H.jumpL_zero hu] at this
  obtain ⟨z, hz⟩ : ∃ z, z = rlim R u - Function.leftLim (rlim R) u := ⟨_, rfl⟩
  have hdR := incr_tendsto hRm' u (rlim_rightCont H.hRm H.hR0 u hu.le) s e hs he hse
  rw [← hz] at hdR hcase
  have hVe : Tendsto (fun n => Vpath x X L R (e n)) atTop (𝓝 (Vpath x X L R u)) := by
    have he' : Tendsto e atTop (𝓝[Ici u] u) :=
      tendsto_nhdsWithin_iff.2 ⟨he, by filter_upwards [hse] with n hn using hn.2⟩
    exact (H.V_rc hu.le).tendsto.comp he'
  have hgc : Continuous g := hg.continuous
  have hz0 : 0 ≤ z := by rw [hz]; exact sub_nonneg.2 (hRm'.leftLim_le le_rfl)
  by_cases hzpos : 0 < z
  · -- an injection jump at `u`
    have hV0 : Vpath x X L R u = 0 := H.V_zero_of_jumpR (by rw [← hz]; exact hzpos)
    have hna : Vpath x X L R u ≠ a := by rw [hV0]; exact H.ha.ne
    have hFF : FF x a X L R g u = (g 0 - g (-z)) / z := by
      simp only [FF, if_neg hna, jumpRatio, H.jumpAt_eq hu, ← hz, if_neg hzpos.ne']
    rw [hFF]
    have h1 : Tendsto (fun n => Vpath x X L R (e n) + (rlim L (e n) - rlim L (s n)) -
        (rlim R (e n) - rlim R (s n))) atTop (𝓝 (-z)) := by
      have := (hVe.add hdL).sub hdR
      rwa [hV0, zero_add, zero_sub] at this
    have h2 := (hgc.tendsto _).comp hVe
    rw [hV0] at h2
    have hnum := h2.sub ((hgc.tendsto _).comp h1)
    have hden : Tendsto (fun n => (rlim L (e n) - rlim L (s n)) + (rlim R (e n) - rlim R (s n)))
        atTop (𝓝 z) := by simpa using hdL.add hdR
    exact hnum.div hden hzpos.ne'
  · have hz00 : z = 0 := le_antisymm (not_lt.1 hzpos) hz0
    have hcont : ContinuousAt (Vpath x X L R) u := hcase.resolve_left hzpos
    have hjump : jumpAt R u = 0 := by rw [H.jumpAt_eq hu, ← hz, hz00]
    rw [hz00] at hdR
    have hclose : ∀ P : ℝ → Prop, (∀ᶠ w in 𝓝 u, P w) →
        ∀ᶠ n in atTop, ∀ w ∈ Ioc (s n) (e n), P w := by
      intro P hP
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hP
      have hsε : ∀ᶠ n in atTop, dist (s n) u < ε := (Metric.tendsto_nhds.1 hs) ε hε
      have heε : ∀ᶠ n in atTop, dist (e n) u < ε := (Metric.tendsto_nhds.1 he) ε hε
      filter_upwards [hsε, heε] with n h1 h2
      intro w hw
      apply hball
      rw [Real.dist_eq] at h1 h2 ⊢
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [hw.1, hw.2]
    rcases hVu with hVa | hV0
    · -- dividend side: `R` does not move near `u`
      have hFF : FF x a X L R g u = -deriv g a := by simp only [FF, if_pos hVa]
      rw [hFF]
      have hnear : ∀ᶠ w in 𝓝 u, 0 < Vpath x X L R w :=
        hcont.eventually (lt_mem_nhds (by rw [hVa]; exact H.ha))
      have hdR0 : ∀ᶠ n in atTop, rlim R (e n) - rlim R (s n) = 0 := by
        filter_upwards [hev, hclose _ hnear] with n hn hw
        by_contra hne
        have hlt : rlim R (s n) < rlim R (e n) :=
          lt_of_le_of_ne (hRm' (hn.2.1.le.trans hn.2.2.1)) (fun h => hne (by rw [h, sub_self]))
        obtain ⟨w, hwI, hw0⟩ := H.R_witness hn.1 (hn.2.1.le.trans hn.2.2.1) hlt
        have := hw w hwI
        rw [hw0] at this; exact lt_irrefl _ this
      have hpos : ∀ᶠ n in atTop, 0 < rlim L (e n) - rlim L (s n) := by
        filter_upwards [hdR0, hev] with n hn hm
        have := hm.2.2.2; simp only [mm, hn, add_zero] at this; exact this
      have hsl := slope_tendsto hg a (fun n => Vpath x X L R (e n))
        (fun n => rlim L (e n) - rlim L (s n)) (by rw [← hVa]; exact hVe) hdL hpos
      refine hsl.neg.congr' ?_
      filter_upwards [hdR0] with n hn
      simp only [QQ, hn, sub_zero, add_zero]
      ring
    · -- injection side: `L` does not move near `u`
      have hna : Vpath x X L R u ≠ a := by rw [hV0]; exact H.ha.ne
      have hFF : FF x a X L R g u = deriv g 0 := by
        simp only [FF, if_neg hna, jumpRatio, hjump, if_true]
      rw [hFF]
      have hnear : ∀ᶠ w in 𝓝 u, Vpath x X L R w < a :=
        hcont.eventually (gt_mem_nhds (by rw [hV0]; exact H.ha))
      have hdL0 : ∀ᶠ n in atTop, rlim L (e n) - rlim L (s n) = 0 := by
        filter_upwards [hev, hclose _ hnear] with n hn hw
        by_contra hne
        have hlt : rlim L (s n) < rlim L (e n) :=
          lt_of_le_of_ne (hLm' (hn.2.1.le.trans hn.2.2.1)) (fun h => hne (by rw [h, sub_self]))
        obtain ⟨w, hwI, hwa⟩ := H.L_witness hn.1 (hn.2.1.le.trans hn.2.2.1) hlt
        have := hw w hwI
        rw [hwa] at this; exact lt_irrefl _ this
      have hpos : ∀ᶠ n in atTop, 0 < rlim R (e n) - rlim R (s n) := by
        filter_upwards [hdL0, hev] with n hn hm
        have := hm.2.2.2; simp only [mm, hn, zero_add] at this; exact this
      have hy : Tendsto (fun n => Vpath x X L R (e n) - (rlim R (e n) - rlim R (s n))) atTop (𝓝 0) := by
        have := hVe.sub hdR
        rwa [hV0, sub_zero] at this
      have hsl := slope_tendsto hg 0 (fun n => Vpath x X L R (e n) - (rlim R (e n) - rlim R (s n)))
        (fun n => rlim R (e n) - rlim R (s n)) hy hdR hpos
      refine hsl.congr' ?_
      filter_upwards [hdL0] with n hn
      simp only [QQ, hn, add_zero, zero_add, sub_add_cancel]

end HypFacts

section Main

variable {x a : ℝ} {X L R : ℝ≥0 → ℝ}

lemma Hyp.limit (H : Hyp x a X L R) (q : ℝ) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    Tendsto (fun n : ℕ => gridSum q x T X L R g n) atTop (𝓝 (lamFun q a T L R g)) := by
  have hLm' := (rlim_basic H.hLm H.hL0).1
  have hRm' := (rlim_basic H.hRm H.hR0).1
  have hLnn := (rlim_basic H.hLm H.hL0).2.1
  have hRnn := (rlim_basic H.hRm H.hR0).2.1
  obtain ⟨hLIio, hLIcc, hLIoc, hL0s, -⟩ := pathMeasure_basic H.hLm H.hL0
  obtain ⟨hRIio, hRIcc, hRIoc, hR0s, -⟩ := pathMeasure_basic H.hRm H.hR0
  -- the measures
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = (pathMeasure L + pathMeasure R).restrict (Icc 0 T) :=
    ⟨_, rfl⟩
  have hμsplit : μ = (pathMeasure L).restrict (Icc 0 T) + (pathMeasure R).restrict (Icc 0 T) := by
    rw [hμ, Measure.restrict_add]
  haveI : IsFiniteMeasure ((pathMeasure L).restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.2 (by rw [hLIcc T hT.le]; exact ENNReal.ofReal_ne_top)
  haveI : IsFiniteMeasure ((pathMeasure R).restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.2 (by rw [hRIcc T hT.le]; exact ENNReal.ofReal_ne_top)
  haveI : IsFiniteMeasure μ := by rw [hμsplit]; infer_instance
  -- cell masses
  have hνcell : ∀ s e : ℝ, 0 ≤ s → s ≤ e →
      (pathMeasure L + pathMeasure R) (Ioc s e) =
        ENNReal.ofReal (rlim L e - rlim L s) + ENNReal.ofReal (rlim R e - rlim R s) := by
    intro s e hs hse
    rw [Measure.add_apply, hLIoc s e hs hse, hRIoc s e hs hse]
  have hCae' : ∀ᵐ t ∂(pathMeasure L), 0 ≤ t ∧ Vpath x X L R t = a := mem_ae_iff.2 H.hC
  have hDae' : ∀ᵐ t ∂(pathMeasure R), 0 ≤ t ∧ Vpath x X L R t = 0 := mem_ae_iff.2 H.hD
  -- Lipschitz bound for `g`
  have hlohi : -(rlim R T) ≤ a + rlim L T := by linarith [hLnn T, hRnn T, H.ha]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.continuous_deriv le_rfl).continuousOn (s := Icc (-(rlim R T)) (a + rlim L T)))
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC _ ⟨le_rfl, hlohi⟩)
  have hLip : ∀ y ∈ Icc (-(rlim R T)) (a + rlim L T), ∀ w ∈ Icc (-(rlim R T)) (a + rlim L T),
      |g y - g w| ≤ C * |y - w| := by
    intro y hy w hw
    have := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (hg.differentiable one_ne_zero) v) hC (convex_Icc _ _) hw hy
    simpa [Real.norm_eq_abs] using this
  have hQb : ∀ s e : ℝ, 0 ≤ s → s ≤ e → e ≤ T → |QQ x X L R g s e| ≤ C := by
    intro s e hs hse heT
    have hdL0 : 0 ≤ rlim L e - rlim L s := sub_nonneg.2 (hLm' hse)
    have hdR0 : 0 ≤ rlim R e - rlim R s := sub_nonneg.2 (hRm' hse)
    have hdL1 : rlim L e - rlim L s ≤ rlim L T := by linarith [hLm' heT, hLnn s]
    have hdR1 : rlim R e - rlim R s ≤ rlim R T := by linarith [hRm' heT, hRnn s]
    have hVe := H.hB e (hs.trans hse)
    have hLT := hLnn T
    have hRT := hRnn T
    unfold QQ
    by_cases hm : (rlim L e - rlim L s) + (rlim R e - rlim R s) = 0
    · rw [hm, div_zero, abs_zero]; exact hCnn
    · have hmpos : 0 < (rlim L e - rlim L s) + (rlim R e - rlim R s) :=
        lt_of_le_of_ne (by linarith) (Ne.symm hm)
      rw [abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
      have h1 := hLip (Vpath x X L R e) ⟨by linarith [hVe.1], by linarith [hVe.2]⟩
        (Vpath x X L R e + (rlim L e - rlim L s) - (rlim R e - rlim R s))
        ⟨by linarith [hVe.1], by linarith [hVe.2]⟩
      have h2 : |Vpath x X L R e - (Vpath x X L R e + (rlim L e - rlim L s) - (rlim R e - rlim R s))|
          ≤ (rlim L e - rlim L s) + (rlim R e - rlim R s) := by
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ C * |Vpath x X L R e - (Vpath x X L R e + (rlim L e - rlim L s) -
            (rlim R e - rlim R s))| := h1
        _ ≤ C * ((rlim L e - rlim L s) + (rlim R e - rlim R s)) :=
            mul_le_mul_of_nonneg_left h2 hCnn
        _ = _ := by ring
  -- the bound for the integrands
  have hBnn : 0 ≤ Real.exp (|q| * T) * C := mul_nonneg (Real.exp_pos _).le hCnn
  have hcb : ∀ n j, j < n → |cc q x T X L R g n j| ≤ Real.exp (|q| * T) * C := by
    intro n j hj
    unfold cc
    rw [abs_mul, Real.abs_exp]
    have ht0 := tg_nonneg hT n (j + 1)
    have htT := tg_le_T hT hj
    have h1 : Real.exp (-q * tg T n (j + 1)) ≤ Real.exp (|q| * T) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith [neg_le_abs q] : 0 ≤ |q| + q) ht0,
        mul_nonneg (abs_nonneg q) (by linarith : 0 ≤ T - tg T n (j + 1))]
    have h2 := hQb _ _ (tg_nonneg hT n j) (tg_mono hT n j) htT
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
  have hFb : ∀ n u, |hfun q x T X L R g n u| ≤ Real.exp (|q| * T) * C := by
    intro n u
    by_cases hex : ∃ j < n, u ∈ Ioc (tg T n j) (tg T n (j + 1))
    · obtain ⟨j, hj, hu⟩ := hex
      rw [hfun_eq hT hj hu]; exact hcb n j hj
    · push Not at hex
      rw [hfun_zero hex, abs_zero]; exact hBnn
  -- the grid sum is an integral
  have hgrid : ∀ n, gridSum q x T X L R g n = ∫ u, hfun q x T X L R g n u ∂μ := by
    intro n
    unfold hfun
    rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator measurableSet_Ioc)]
    unfold gridSum
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
    have hs0 := tg_nonneg hT n j
    have hse := tg_mono hT n j
    have heT := tg_le_T hT hj'
    have hsub : Ioc (tg T n j) (tg T n (j + 1)) ⊆ Icc 0 T :=
      fun w hw => ⟨hs0.trans hw.1.le, hw.2.trans heT⟩
    have hcell : μ.real (Ioc (tg T n j) (tg T n (j + 1))) = mm L R (tg T n j) (tg T n (j + 1)) := by
      rw [measureReal_def, hμ, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub,
        hνcell _ _ hs0 hse, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (sub_nonneg.2 (hLm' hse)), ENNReal.toReal_ofReal (sub_nonneg.2 (hRm' hse))]
      rfl
    rw [hcell]
    unfold cc
    have hte := H.term_eq g hs0 hse
    rw [hte]
    ring
  -- the good set
  have hcount := countable_disc (Vpath x X L R) (fun u hu => H.V_ll hu) (fun u hu => H.V_rc hu.le)
  have hgoodν : ∀ᵐ u ∂(pathMeasure L + pathMeasure R),
      0 < u ∧ (Vpath x X L R u = a ∨ Vpath x X L R u = 0) ∧
      (0 < rlim R u - Function.leftLim (rlim R) u ∨ ContinuousAt (Vpath x X L R) u) ∧
      (∀ n j : ℕ, u ∈ Ioc (tg T n j) (tg T n (j + 1)) → 0 < mm L R (tg T n j) (tg T n (j + 1))) := by
    -- (i) positivity
    have h0L : pathMeasure L {0} = 0 := by
      rw [hL0s]; show ENNReal.ofReal (Function.rightLim (pathExt L) 0) = 0; rw [H.hLr0]; simp
    have h0R : pathMeasure R {0} = 0 := by
      rw [hR0s]
      have := rlim_of_rightCont H.hRm H.hR0 H.hRc 0
      simp only [NNReal.coe_zero] at this
      rw [this, H.hR0]; simp
    have hpos : ∀ᵐ u ∂(pathMeasure L + pathMeasure R), 0 < u := by
      rw [ae_add_measure_iff]
      constructor
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0L, measure_eq_zero_iff_ae_notMem.1 hLIio]
          with u h1 h2
        simp only [mem_singleton_iff, mem_Iio, not_lt] at h1 h2
        exact lt_of_le_of_ne h2 (Ne.symm h1)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0R, measure_eq_zero_iff_ae_notMem.1 hRIio]
          with u h1 h2
        simp only [mem_singleton_iff, mem_Iio, not_lt] at h1 h2
        exact lt_of_le_of_ne h2 (Ne.symm h1)
    -- (ii) the support conditions
    have hCae : ∀ᵐ t ∂(pathMeasure L), 0 ≤ t ∧ Vpath x X L R t = a := mem_ae_iff.2 H.hC
    have hDae : ∀ᵐ t ∂(pathMeasure R), 0 ≤ t ∧ Vpath x X L R t = 0 := mem_ae_iff.2 H.hD
    have hV : ∀ᵐ u ∂(pathMeasure L + pathMeasure R), Vpath x X L R u = a ∨ Vpath x X L R u = 0 := by
      rw [ae_add_measure_iff]
      exact ⟨hCae.mono fun u hu => Or.inl hu.2, hDae.mono fun u hu => Or.inr hu.2⟩
    -- (iii) discontinuities without an injection jump are null
    have hdisc : (pathMeasure L + pathMeasure R) {u | 0 < u ∧ ¬ ContinuousAt (Vpath x X L R) u ∧
        ¬ (0 < rlim R u - Function.leftLim (rlim R) u)} = 0 := by
      set S := {u | 0 < u ∧ ¬ ContinuousAt (Vpath x X L R) u ∧
        ¬ (0 < rlim R u - Function.leftLim (rlim R) u)} with hS
      have hSc : S.Countable := Set.Countable.mono (fun u (hu : u ∈ S) =>
        (⟨hu.1, hu.2.1⟩ : 0 < u ∧ ¬ ContinuousAt (Vpath x X L R) u)) hcount
      rw [← biUnion_of_singleton S, measure_biUnion_null_iff hSc]
      intro w hw
      rw [Measure.add_apply, pm_singleton H.hLm H.hL0, pm_singleton H.hRm H.hR0,
        H.jumpL_zero hw.1, ENNReal.ofReal_zero, zero_add]
      exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hw.2.2)
    -- (iv) null cells
    have hcells : (pathMeasure L + pathMeasure R) (⋃ n : ℕ, ⋃ j : ℕ,
        {u | u ∈ Ioc (tg T n j) (tg T n (j + 1)) ∧ mm L R (tg T n j) (tg T n (j + 1)) ≤ 0}) = 0 := by
      refine measure_iUnion_null fun n => measure_iUnion_null fun j => ?_
      by_cases hm : mm L R (tg T n j) (tg T n (j + 1)) ≤ 0
      · refine measure_mono_null (fun w hw => hw.1) ?_
        have hs0 := tg_nonneg hT n j
        have hse := tg_mono hT n j
        rw [hνcell _ _ hs0 hse]
        have h1 := sub_nonneg.2 (hLm' hse)
        have h2 := sub_nonneg.2 (hRm' hse)
        unfold mm at hm
        rw [ENNReal.ofReal_eq_zero.2 (by linarith), ENNReal.ofReal_eq_zero.2 (by linarith), add_zero]
      · exact measure_mono_null (fun w hw => (hm hw.2).elim) measure_empty
    filter_upwards [hpos, hV, measure_eq_zero_iff_ae_notMem.1 hdisc,
      measure_eq_zero_iff_ae_notMem.1 hcells] with u hu0 hVu hd hc
    refine ⟨hu0, hVu, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      exact hd ⟨hu0, hno.2, not_lt.2 hno.1⟩
    · intro n j hu
      by_contra hno
      exact hc (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨j, hu, not_lt.1 hno⟩⟩)
  have hgood := ae_restrict_of_ae (s := Icc 0 T) hgoodν
  rw [← hμ] at hgood
  have hIcc : ∀ᵐ u ∂μ, u ∈ Icc 0 T := by rw [hμ]; exact ae_restrict_mem measurableSet_Icc
  -- pointwise limit
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun n => hfun q x T X L R g n u) atTop
      (𝓝 (Hlim q x a X L R g u)) := by
    filter_upwards [hgood, hIcc] with u hu huI
    obtain ⟨hu0, hVu, hcase, hcells⟩ := hu
    obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, ∀ n, 0 < n →
        j n < n ∧ u ∈ Ioc (tg T n (j n)) (tg T n (j n + 1)) :=
      ⟨fun n => ⌈u * n / T⌉₊ - 1, fun n hn => grid_index hT hu0 huI.2 hn⟩
    have hTn := tendsto_const_div_atTop_nhds_zero_nat T
    have hs : Tendsto (fun n => tg T n (j n)) atTop (𝓝 u) := by
      have h1 : Tendsto (fun n : ℕ => u - T / n) atTop (𝓝 u) := by
        simpa using (tendsto_const_nhds (x := u)).sub hTn
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have h3 := (hj n hn).2
        have h2 := tg_succ_sub T n (j n)
        linarith [h3.1, h3.2]
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact (hj n hn).2.1.le
    have he : Tendsto (fun n => tg T n (j n + 1)) atTop (𝓝 u) := by
      have h1 : Tendsto (fun n : ℕ => u + T / n) atTop (𝓝 u) := by
        simpa using (tendsto_const_nhds (x := u)).add hTn
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact (hj n hn).2.2
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have h3 := (hj n hn).2
        have h2 := tg_succ_sub T n (j n)
        linarith [h3.1, h3.2]
    have hQ := H.QQ_tendsto hg hu0 hVu hcase _ _ hs he (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ⟨tg_nonneg hT n (j n), (hj n hn).2.1, (hj n hn).2.2, hcells n (j n) (hj n hn).2⟩)
    have hexp : Tendsto (fun n => Real.exp (-q * tg T n (j n + 1))) atTop (𝓝 (Real.exp (-q * u))) :=
      (Real.continuous_exp.tendsto _).comp (he.const_mul (-q))
    have hprod := hexp.mul hQ
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hfun_eq hT (hj n hn).1 (hj n hn).2]
    rfl
  -- dominated convergence
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|q| * T) * C)
    (fun n => (hfun_meas q x T X L R g n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun u => by rw [Real.norm_eq_abs]; exact hFb n u)) hlim
  have hHmeas : AEStronglyMeasurable (Hlim q x a X L R g) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hfun_meas q x T X L R g n).aestronglyMeasurable) hlim
  have hHb : ∀ᵐ u ∂μ, ‖Hlim q x a X L R g u‖ ≤ Real.exp (|q| * T) * C :=
    hlim.mono fun u hu => le_of_tendsto' hu.norm (fun n => by rw [Real.norm_eq_abs]; exact hFb n u)
  have hHint : Integrable (Hlim q x a X L R g) μ := (integrable_const _).mono' hHmeas hHb
  rw [hμsplit] at hHint
  have hHint2 := integrable_add_measure.1 hHint
  have hfinal : ∫ u, Hlim q x a X L R g u ∂μ = lamFun q a T L R g := by
    rw [hμsplit, integral_add_measure hHint2.1 hHint2.2]
    unfold lamFun
    congr 1
    · have hae : ∀ᵐ u ∂((pathMeasure L).restrict (Icc 0 T)),
          Hlim q x a X L R g u = -(deriv g a) * Real.exp (-q * u) := by
        refine ae_restrict_of_ae (hCae'.mono fun u hu => ?_)
        simp only [Hlim, FF, if_pos hu.2]; ring
      rw [integral_congr_ae hae, integral_const_mul]
      congr 1
      unfold discOn
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (Real.exp_pos _).le)
        (Continuous.aestronglyMeasurable (by fun_prop))]
    · have hae : ∀ᵐ u ∂((pathMeasure R).restrict (Icc 0 T)),
          Hlim q x a X L R g u = Real.exp (-q * u) * jumpRatio g (jumpAt R u) := by
        refine ae_restrict_of_ae (hDae'.mono fun u hu => ?_)
        have hna : Vpath x X L R u ≠ a := by rw [hu.2]; exact H.ha.ne
        simp only [Hlim, FF, if_neg hna]
      exact integral_congr_ae hae
  rw [show (fun n => gridSum q x T X L R g n) = fun n => ∫ u, hfun q x T X L R g n u ∂μ from
    funext hgrid, ← hfinal]
  exact hDCT

end Main

end AvramDividend.BailOut.T1.PathAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

theorem path_limit (q x a T : ℝ) (ha : 0 < a) (hT : 0 < T) (X L R : ℝ≥0 → ℝ)
    (hX0 : X 0 = 0) (hXrc : ∀ t : ℝ≥0, ContinuousWithinAt X (Ici t) t)
    (hXll : ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto X (𝓝[<] t) (𝓝 l))
    (hLm : Monotone L) (hRm : Monotone R) (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hLc : ∀ t : ℝ≥0, ContinuousWithinAt L (Iic t) t)
    (hRc : ∀ t : ℝ≥0, ContinuousWithinAt R (Ici t) t)
    (hA : ∀ t : ℝ≥0, 0 < t → x + X t - L t + R t ∈ Icc 0 a)
    (hB : ∀ t : ℝ, 0 ≤ t → Vpath x X L R t ∈ Icc 0 a)
    (hC : pathMeasure L {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = a}ᶜ = 0)
    (hD : pathMeasure R {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = 0}ᶜ = 0)
    (hLr0 : Function.rightLim (pathExt L) 0 = 0)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    Tendsto (fun n : ℕ => gridSum q x T X L R g n) atTop (𝓝 (lamFun q a T L R g)) :=
  PathAux.Hyp.limit (show PathAux.Hyp x a X L R from
    ⟨ha, hXrc, hXll, hLm, hRm, hL0, hR0, hLc, hRc, hA, hB, hC, hD, hLr0⟩) q hT hg

end AvramDividend.BailOut.T1



/-!
# T1 module Grid: two-sided time-grid telescoping along a double-barrier policy

For a test function `g ∈ C¹(ℝ)`, Lipschitz on `(-∞, a+1]`, with the one-step property for `g`
and for `-g` (two-sided; obtained from `VF.step_affine` in module `T1_Step`), and a double-barrier
policy from `x ∈ [0, a]` with integrable `L_T, R_T`:
`|E[e^{-qT} g(V_T)] - g(x) - E[Λ_T(g)]| ≤ 2 ε T`, where `Λ_T(g) = lamFun q a T L R g`.

Proof. Grid `t_j = jT/n`, `V_j = controlledRight Lv x π t_j` (a.s. in `[0,a]`,
`𝓕_{t_j}`-measurable by right-continuity of the filtration), `V_0 = x` a.s. (no lump sum: an atom
of `dL` at `0` needs `x - L_{0+} = a`), `G = linExt g (a+1) s₁`. Telescoping:
`e^{-qT} g(V_n) - g(V_0) = ∑_j e^{-q t_j}[e^{-qh} G(V_j + ΔX_j) - g(V_j)]
   + ∑_j e^{-q t_{j+1}}[g(V_{j+1}) - G(V_j + ΔX_j)]`.
The expectation of the first sum is in `[-2εT, 2εT]` (`StepProp` for `g` and `-g`). The second sum
equals `gridSum` for large `n` pathwise (`L_{·+}` is continuous for double-barrier paths, so
`V_j + ΔX_j = V_{j+1} + ΔL_j - ΔR_j ≤ a + 1` eventually), it tends to `Λ_T(g)` a.s. by
`path_limit`, and it is dominated by `(|K| + |s₁|)(L_{T+1} + R_T)`; dominated convergence concludes.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.GridAux

open AvramDividend.BailOut AvramDividend.BailOut.VF AvramDividend.BailOut.T1

lemma pathExt_mono' {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

lemma linExt_cont {g : ℝ → ℝ} (hg : Continuous g) (M s : ℝ) : Continuous (linExt g M s) := by
  unfold linExt
  refine Continuous.if_le hg (continuous_const.add (continuous_const.mul
    (continuous_id.sub continuous_const))) continuous_id continuous_const ?_
  intro y hy
  have hy' : y = M := hy
  rw [hy']; ring

lemma linExt_eq {g : ℝ → ℝ} {M s y : ℝ} (hy : y ≤ M) : linExt g M s y = g y := by
  simp [linExt, hy]

lemma pathMeasure_eq' {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    pathMeasure A = (pathExt_mono' hA h0).stieltjesFunction.measure := by
  unfold pathMeasure
  rw [dif_pos (pathExt_mono' hA h0)]

lemma stieltjes_eq' {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) (s : ℝ) :
    (pathExt_mono' hA h0).stieltjesFunction s = rlim A s := by
  rw [Monotone.stieltjesFunction_eq]; rfl

lemma rlim_le_of_lt {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) {s t : ℝ} (hst : s < t) :
    rlim A s ≤ pathExt A t :=
  (pathExt_mono' hA h0).rightLim_le hst

lemma atom_lower {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (rlim A t - A t.toNNReal) ≤ pathMeasure A {t} := by
  rw [pathMeasure_eq' hA h0, StieltjesFunction.measure_singleton]
  apply ENNReal.ofReal_le_ofReal
  rw [stieltjes_eq' hA h0]
  have hle : Function.leftLim ((pathExt_mono' hA h0).stieltjesFunction) t ≤ A t.toNNReal := by
    have htend := (pathExt_mono' hA h0).stieltjesFunction.mono.tendsto_leftLim t
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [stieltjes_eq' hA h0]
    have := rlim_le_of_lt hA h0 (show s < t from hs)
    have hp : pathExt A t = A t.toNNReal := by simp [pathExt, not_lt.mpr ht.le]
    linarith
  linarith

/-- Deterministic facts for a double-barrier path: no initial lump sum and `L_{·+}` continuous. -/
lemma db_rlim_facts {x a : ℝ} (hx : x ≤ a) {X L R : ℝ≥0 → ℝ} (hX0 : X 0 = 0)
    (hLm : Monotone L) (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hLc : ∀ t : ℝ≥0, ContinuousWithinAt L (Iic t) t)
    (hA : ∀ t : ℝ≥0, 0 < t → x + X t - L t + R t ∈ Icc 0 a)
    (hC : pathMeasure L {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = a}ᶜ = 0) :
    rlim L 0 = 0 ∧ Continuous (rlim L) := by
  have hrb := rlim_basic hLm hL0
  have hmemS : ∀ t : ℝ, 0 < pathMeasure L {t} → 0 ≤ t ∧ Vpath x X L R t = a := by
    intro t ht
    by_contra hn
    have hsub : ({t} : Set ℝ) ⊆ {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = a}ᶜ := by
      intro s hs; rw [mem_singleton_iff] at hs; subst hs; exact hn
    have := measure_mono (μ := pathMeasure L) hsub
    rw [hC] at this
    exact absurd (le_antisymm this bot_le) ht.ne'
  have h0 : rlim L 0 = 0 := by
    by_contra hne
    have hpos : 0 < rlim L 0 := lt_of_le_of_ne (hrb.2.1 0) (Ne.symm hne)
    have hat : 0 < pathMeasure L {0} := by
      rw [(pathMeasure_basic hLm hL0).2.2.2.1]; exact ENNReal.ofReal_pos.mpr hpos
    obtain ⟨-, hV⟩ := hmemS 0 hat
    unfold Vpath at hV
    simp only [Real.toNNReal_zero, hX0, hR0] at hV
    have : rlim L 0 = Function.rightLim (pathExt L) 0 := rfl
    linarith
  have hjump : ∀ t : ℝ, 0 < t → rlim L t ≤ L t.toNNReal := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hat : 0 < pathMeasure L {t} :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) (atom_lower hLm hL0 ht)
    obtain ⟨-, hV⟩ := hmemS t hat
    have hA' := (hA t.toNNReal (Real.toNNReal_pos.mpr ht)).2
    unfold Vpath at hV
    have : rlim L t = Function.rightLim (pathExt L) t := rfl
    linarith
  refine ⟨h0, ?_⟩
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h | h | h
  · have hev : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] rlim L := by
      filter_upwards [Iio_mem_nhds h] with s hs; exact (hrb.2.2.1 s hs).symm
    exact continuousAt_const.congr hev
  · subst h
    have hl : ContinuousWithinAt (rlim L) (Iic 0) 0 := by
      refine (continuousWithinAt_const (b := (0:ℝ))).congr (fun s hs => ?_) h0
      rcases eq_or_lt_of_le (show s ≤ 0 from hs) with h' | h'
      · rw [h', h0]
      · exact hrb.2.2.1 s h'
    have hr := rlim_rightCont hLm hL0 0 le_rfl
    have := hl.union hr
    rwa [Iic_union_Ici, continuousWithinAt_univ] at this
  · have hr := rlim_rightCont hLm hL0 t h.le
    have heq : rlim L t = L t.toNNReal := by
      refine le_antisymm (hjump t h) ?_
      have := hrb.2.2.2 t.toNNReal
      rwa [Real.coe_toNNReal t h.le] at this
    have hl : ContinuousWithinAt (rlim L) (Iic t) t := by
      have hlow : ∀ᶠ s in 𝓝[≤] t, L s.toNNReal ≤ rlim L s := by
        filter_upwards [Ioc_mem_nhdsLE h] with s hs
        have := hrb.2.2.2 s.toNNReal
        rwa [Real.coe_toNNReal s hs.1.le] at this
      have hup : ∀ᶠ s in 𝓝[≤] t, rlim L s ≤ L t.toNNReal := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [← heq]; exact hrb.1 hs
      have h1 : Tendsto Real.toNNReal (𝓝[≤] t) (𝓝[≤] t.toNNReal) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact Real.toNNReal_le_toNNReal hs
      have hLt : Tendsto (fun s : ℝ => L s.toNNReal) (𝓝[≤] t) (𝓝 (L t.toNNReal)) :=
        (hLc t.toNNReal).tendsto.comp h1
      rw [ContinuousWithinAt, heq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLt tendsto_const_nhds hlow hup
    have := hl.union hr
    rwa [Iic_union_Ici, continuousWithinAt_univ] at this

lemma cell_bound {g : ℝ → ℝ} {a K s₁ : ℝ}
    (hK : ∀ u v : ℝ, u ≤ a + 1 → v ≤ a + 1 → |g u - g v| ≤ K * |u - v|)
    {V' y dL dR : ℝ} (hV' : V' ≤ a) (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) (hy : y = V' + dL - dR) :
    |g V' - linExt g (a + 1) s₁ y| ≤ (|K| + |s₁|) * (dL + dR) := by
  have hKa : 0 ≤ |K| := abs_nonneg K
  have hsa : 0 ≤ |s₁| := abs_nonneg s₁
  by_cases hya : y ≤ a + 1
  · rw [linExt_eq hya]
    have h1 := hK V' y (by linarith) hya
    have h2 : |V' - y| ≤ dL + dR := by
      rw [abs_le]; constructor <;> linarith
    calc |g V' - g y| ≤ K * |V' - y| := h1
      _ ≤ |K| * |V' - y| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
      _ ≤ |K| * (dL + dR) := mul_le_mul_of_nonneg_left h2 hKa
      _ ≤ (|K| + |s₁|) * (dL + dR) := by nlinarith
  · push Not at hya
    have hlin : linExt g (a + 1) s₁ y = g (a + 1) + s₁ * (y - (a + 1)) := by
      simp [linExt, not_le.mpr hya]
    rw [hlin]
    have h1 := hK V' (a + 1) (by linarith) le_rfl
    have hab : |V' - (a + 1)| ≤ dL := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |s₁ * (y - (a + 1))| ≤ |s₁| * dL := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ hsa
      rw [abs_le]; constructor <;> linarith
    calc |g V' - (g (a + 1) + s₁ * (y - (a + 1)))|
        = |(g V' - g (a + 1)) - s₁ * (y - (a + 1))| := by ring_nf
      _ ≤ |g V' - g (a + 1)| + |s₁ * (y - (a + 1))| := abs_sub _ _
      _ ≤ |K| * dL + |s₁| * dL := by
          gcongr
          calc |g V' - g (a + 1)| ≤ K * |V' - (a + 1)| := h1
            _ ≤ |K| * |V' - (a + 1)| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
            _ ≤ |K| * dL := mul_le_mul_of_nonneg_left hab hKa
      _ ≤ (|K| + |s₁|) * (dL + dR) := by nlinarith

lemma tg_nonneg {T : ℝ} (hT : 0 < T) (n j : ℕ) : 0 ≤ tg T n j := by
  unfold tg; positivity

lemma tg_succ {T : ℝ} (n j : ℕ) : tg T n (j + 1) = tg T n j + T / n := by
  unfold tg; push_cast; ring

lemma tg_zero {T : ℝ} (n : ℕ) : tg T n 0 = 0 := by
  unfold tg; simp

lemma tg_self {T : ℝ} {n : ℕ} (hn : n ≠ 0) : tg T n n = T := by
  unfold tg; field_simp

lemma tg_le {T : ℝ} (hT : 0 < T) {n j : ℕ} (hj : j ≤ n) : tg T n j ≤ T := by
  unfold tg
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp; exact hT.le
  · have hn : (0:ℝ) < n := by exact_mod_cast h
    rw [div_le_iff₀ hn]
    have : (j:ℝ) ≤ n := by exact_mod_cast hj
    nlinarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma cR_measF (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (t : ℝ) (ht : 0 ≤ t) : Measurable[𝓕 t.toNNReal] (fun ω => controlledRight Lv x π t ω) := by
  have h1 := rlim_measurable π.L hpol.1 hpol.2.2.1 hpol.2.2.2.2.2.2.1
    Lv.filtration_right_continuous t.toNNReal
  have hco : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht
  rw [hco] at h1
  have hX : Measurable[𝓕 t.toNNReal] (Lv.X t.toNNReal) := (Lv.adapted t.toNNReal)
  have hR : Measurable[𝓕 t.toNNReal] (π.R t.toNNReal) := (hpol.2.2.2.2.2.2.2 _)
  exact ((measurable_const.add hX).sub h1).add hR

lemma X_meas (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

end AvramDividend.BailOut.T1.GridAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem grid_two_sided (Lv : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) {a : ℝ}
    (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc 0 a) {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π)
    (hfin : ∀ T : ℝ≥0, Integrable (π.L T) P ∧ Integrable (π.R T) P)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (K : ℝ)
    (hK : ∀ u v : ℝ, u ≤ a + 1 → v ≤ a + 1 → |g u - g v| ≤ K * |u - v|)
    (s₁ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hstep : StepProp Lv q a ε g (linExt g (a + 1) s₁))
    (hstep' : StepProp Lv q a ε (fun y => -g y) (fun y => -linExt g (a + 1) s₁ y))
    (T : ℝ) (hT : 0 < T) :
    Integrable (fun ω => lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g) P ∧
      |∫ ω, Real.exp (-q * T) * g (controlledRight Lv x π T ω) ∂P - g x -
          ∫ ω, lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g ∂P| ≤ 2 * ε * T := by
  classical
  have hpol := hπ.1
  obtain ⟨h₀, hh₀, hS⟩ := hstep
  obtain ⟨h₀', hh₀', hS'⟩ := hstep'
  have hgc : Continuous g := hg.continuous
  have hGc : Continuous (linExt g (a + 1) s₁) := GridAux.linExt_cont hgc _ _
  have hVm : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => controlledRight Lv x π t ω) := fun t ht =>
    (GridAux.cR_measF Lv hpol t ht).mono (𝓕.le _) le_rfl
  have hXm : ∀ t : ℝ≥0, Measurable (Lv.X t) := GridAux.X_meas Lv
  have hK0 : 0 ≤ |K| + |s₁| := by positivity
  -- the good event
  have hgood : ∀ᵐ ω ∂P, (∀ t : ℝ, 0 ≤ t → controlledRight Lv x π t ω ∈ Icc 0 a) ∧
      rlim (fun s => π.L s ω) 0 = 0 ∧ Continuous (rlim (fun s => π.L s ω)) ∧
      Tendsto (fun n : ℕ => gridSum q x T (fun t => Lv.X t ω) (fun t => π.L t ω)
        (fun t => π.R t ω) g n) atTop
        (𝓝 (lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g)) := by
    filter_upwards [hπ.2] with ω hω
    obtain ⟨hA, hB, hC, hD, -⟩ := hω
    have hr := GridAux.db_rlim_facts hx.2 (X := fun t => Lv.X t ω) (L := fun t => π.L t ω)
      (R := fun t => π.R t ω) (Lv.X_zero ω) (hpol.1 ω)
      (hpol.2.2.1 ω) (hpol.2.2.2.1 ω) (hpol.2.2.2.2.1 ω) hA hC
    exact ⟨hB, hr.1, hr.2, path_limit q x a T ha hT _ _ _ (Lv.X_zero ω) (Lv.right_continuous ω)
      (Lv.left_limits ω) (hpol.1 ω) (hpol.2.1 ω) (hpol.2.2.1 ω) (hpol.2.2.2.1 ω)
      (hpol.2.2.2.2.1 ω) (hpol.2.2.2.2.2.1 ω) hA hB hC hD hr.1 g hg⟩
  -- the objects
  obtain ⟨Yf, hY⟩ : ∃ Yf : ℕ → ℕ → Ω → ℝ, ∀ n j ω, Yf n j ω = linExt g (a + 1) s₁
      (controlledRight Lv x π (tg T n j) ω +
        (Lv.X (tg T n (j + 1)).toNNReal ω - Lv.X (tg T n j).toNNReal ω)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Ω → ℝ, ∀ n ω, S n ω = ∑ j ∈ Finset.range n,
      Real.exp (-q * tg T n (j + 1)) * (g (controlledRight Lv x π (tg T n (j + 1)) ω) - Yf n j ω) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Af, hA⟩ : ∃ Af : ℕ → ℕ → Ω → ℝ, ∀ n j ω, Af n j ω =
      Real.exp (-q * tg T n (j + 1)) * Yf n j ω -
        Real.exp (-q * tg T n j) * g (controlledRight Lv x π (tg T n j) ω) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Ω → ℝ, ∀ ω, Bd ω = (|K| + |s₁|) * (π.L (T + 1).toNNReal ω +
      π.R T.toNNReal ω) := ⟨_, fun _ => rfl⟩
  have hBint : Integrable Bd P := by
    have : Bd = fun ω => (|K| + |s₁|) * (π.L (T + 1).toNNReal ω + π.R T.toNNReal ω) := funext hBd
    rw [this]; exact ((hfin _).1.add (hfin _).2).const_mul _
  have hSm : ∀ n, Measurable (S n) := by
    intro n
    have : S n = fun ω => ∑ j ∈ Finset.range n, Real.exp (-q * tg T n (j + 1)) *
        (g (controlledRight Lv x π (tg T n (j + 1)) ω) - linExt g (a + 1) s₁
          (controlledRight Lv x π (tg T n j) ω +
            (Lv.X (tg T n (j + 1)).toNNReal ω - Lv.X (tg T n j).toNNReal ω))) := by
      funext ω; rw [hSdef]; simp only [hY]
    rw [this]
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul ((hgc.measurable.comp (hVm _ (GridAux.tg_nonneg hT n (j + 1)))).sub
      (hGc.measurable.comp ((hVm _ (GridAux.tg_nonneg hT n j)).add ((hXm _).sub (hXm _)))))
  have hSae : ∀ n, AEStronglyMeasurable (S n) P := fun n => (hSm n).aestronglyMeasurable
  -- domination
  have hbound : ∀ n, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ Bd ω := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hB, hr0, -, -⟩ := hω
    have hLm := hpol.1 ω
    have hRm := hpol.2.1 ω
    have hrm := (rlim_basic hLm (hpol.2.2.1 ω)).1
    have hterm : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        |c * (g (controlledRight Lv x π t' ω) - linExt g (a + 1) s₁ (controlledRight Lv x π t ω +
          (Lv.X t'.toNNReal ω - Lv.X t.toNNReal ω)))| ≤
        (|K| + |s₁|) * ((rlim (fun s => π.L s ω) t' - rlim (fun s => π.L s ω) t) +
          (π.R t'.toNNReal ω - π.R t.toNNReal ω)) := by
      intro t t' ht htt' c hc0 hc1
      have h1 := GridAux.cell_bound (s₁ := s₁) hK (hB t' (ht.trans htt')).2
        (sub_nonneg.2 (hrm htt')) (sub_nonneg.2 (hRm (Real.toNNReal_le_toNNReal htt')))
        (y := controlledRight Lv x π t ω + (Lv.X t'.toNNReal ω - Lv.X t.toNNReal ω))
        (by unfold controlledRight rlim; ring)
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h1
    rw [Real.norm_eq_abs, hBd, hSdef]
    simp only [hY]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hterm (tg T n j) (tg T n (j + 1))
      (GridAux.tg_nonneg hT n j)
      (by rw [GridAux.tg_succ]; linarith [div_nonneg hT.le (Nat.cast_nonneg (α := ℝ) n)]) _
      (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith [GridAux.tg_nonneg hT n (j + 1)])))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun j => rlim (fun s => π.L s ω) (tg T n j)),
      Finset.sum_range_sub (fun j => π.R (tg T n j).toNNReal ω)]
    rw [GridAux.tg_zero, hr0, Real.toNNReal_zero, hpol.2.2.2.1 ω]
    have h1 : rlim (fun s => π.L s ω) (tg T n n) ≤ π.L (T + 1).toNNReal ω := by
      have := GridAux.rlim_le_of_lt hLm (hpol.2.2.1 ω)
        (show tg T n n < T + 1 by linarith [GridAux.tg_le hT (le_refl n)])
      unfold pathExt at this; rwa [if_neg (by linarith)] at this
    have h2 : π.R (tg T n n).toNNReal ω ≤ π.R T.toNNReal ω :=
      hRm (Real.toNNReal_le_toNNReal (GridAux.tg_le hT le_rfl))
    apply mul_le_mul_of_nonneg_left _ hK0
    linarith
  -- a.s. convergence
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop
      (𝓝 (lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g)) := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hB, -, hrc, hgl⟩ := hω
    refine hgl.congr' ?_
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0:ℝ)) (b := T)).uniformContinuousOn_of_continuous
        hrc.continuousOn) 1 one_pos
    have hev : ∀ᶠ n : ℕ in atTop, T / n < δ :=
      (tendsto_const_div_atTop_nhds_zero_nat T) (Iio_mem_nhds hδ)
    filter_upwards [hev] with n hn
    rw [hSdef]
    simp only [hY, gridSum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
    have hTn : 0 ≤ T / n := div_nonneg hT.le (Nat.cast_nonneg n)
    have ht0 := GridAux.tg_nonneg hT n j
    have ht1 := GridAux.tg_le hT hj'
    have hsucc := GridAux.tg_succ (T := T) n j
    have hd : dist (rlim (fun s => π.L s ω) (tg T n (j + 1)))
        (rlim (fun s => π.L s ω) (tg T n j)) < 1 := by
      apply hδu _ ⟨by linarith, ht1⟩ _ ⟨ht0, by linarith⟩
      rw [Real.dist_eq, hsucc, add_sub_cancel_left, abs_of_nonneg hTn]
      exact hn
    rw [Real.dist_eq] at hd
    have hd' := (le_abs_self _).trans_lt hd
    have hdR : π.R (tg T n j).toNNReal ω ≤ π.R (tg T n (j + 1)).toNNReal ω :=
      hpol.2.1 ω (Real.toNNReal_le_toNNReal (by linarith))
    have hVb := (hB (tg T n (j + 1)) (by linarith)).2
    have hyle : controlledRight Lv x π (tg T n j) ω +
        (Lv.X (tg T n (j + 1)).toNNReal ω - Lv.X (tg T n j).toNNReal ω) ≤ a + 1 := by
      unfold controlledRight at hVb ⊢; unfold rlim at hd'; linarith
    rw [GridAux.linExt_eq hyle]
    rfl
  -- dominated convergence
  have hDCT := tendsto_integral_of_dominated_convergence Bd hSae hBint hbound hlim
  have hΛm : AEStronglyMeasurable
      (fun ω => lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hSae hlim
  have hΛb : ∀ᵐ ω ∂P, ‖lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g‖ ≤ Bd ω := by
    filter_upwards [hlim, ae_all_iff.2 hbound] with ω h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have hΛint : Integrable (fun ω => lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) g) P :=
    hBint.mono' hΛm hΛb
  refine ⟨hΛint, ?_⟩
  -- integrability of g(V_t)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hgV : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => g (controlledRight Lv x π t ω)) P := by
    intro t ht
    refine (integrable_const M).mono' (hgc.measurable.comp (hVm t ht)).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω hω
    exact hM _ (hω.1 t ht)
  have hV0 : ∫ ω, g (controlledRight Lv x π 0 ω) ∂P = g x := by
    rw [integral_congr_ae (g := fun _ => g x) ?_]
    · simp
    · filter_upwards [hgood] with ω hω
      have h0 : controlledRight Lv x π 0 ω = x := by
        have := hω.2.1
        unfold rlim at this
        unfold controlledRight; rw [this, Real.toNNReal_zero, Lv.X_zero, hpol.2.2.2.1 ω]; ring
      rw [h0]
  -- per-n estimate
  have hper : ∀ᶠ n : ℕ in atTop, |∫ ω, Real.exp (-q * T) * g (controlledRight Lv x π T ω) ∂P -
      g x - ∫ ω, S n ω ∂P| ≤ 2 * ε * T := by
    have hmin : 0 < min h₀ h₀' := lt_min hh₀ hh₀'
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat T) (Iio_mem_nhds hmin),
      eventually_ge_atTop 1] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    have hnR : (0:ℝ) < n := by exact_mod_cast hn1
    have hlt0 : T / n < h₀ := lt_of_lt_of_le hn (min_le_left _ _)
    have hlt0' : T / n < h₀' := lt_of_lt_of_le hn (min_le_right _ _)
    have hj : ∀ j : ℕ, Integrable (fun ω => Yf n j ω) P ∧
        |∫ ω, Af n j ω ∂P| ≤ T / n * (2 * ε) := by
      intro j
      have ht0 := GridAux.tg_nonneg hT n j
      have hsucc := GridAux.tg_succ (T := T) n j
      have ht1 : 0 ≤ tg T n (j + 1) := GridAux.tg_nonneg hT n (j + 1)
      have hts : ((tg T n (j + 1)).toNNReal : ℝ) - ((tg T n j).toNNReal : ℝ) = T / n := by
        rw [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ ht1, hsucc]; ring
      have hst : (tg T n j).toNNReal < (tg T n (j + 1)).toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ ht1, hsucc]
        have : 0 < T / n := div_pos hT hnR
        linarith
      have hZm : Measurable[𝓕 (tg T n j).toNNReal]
          (fun ω => max 0 (min a (controlledRight Lv x π (tg T n j) ω))) :=
        measurable_const.max (measurable_const.min (GridAux.cR_measF Lv hpol _ ht0))
      have hZb : ∀ ω, 0 ≤ max 0 (min a (controlledRight Lv x π (tg T n j) ω)) ∧
          max 0 (min a (controlledRight Lv x π (tg T n j) ω)) ≤ a :=
        fun ω => ⟨le_max_left _ _, max_le ha.le (min_le_left _ _)⟩
      obtain ⟨hI1, hE1⟩ := hS _ _ hst (by rw [hts]; exact hlt0) (fun _ => (1:ℝ)) _
        measurable_const hZm (fun _ => Or.inr rfl) hZb
      obtain ⟨-, hE2⟩ := hS' _ _ hst (by rw [hts]; exact hlt0') (fun _ => (1:ℝ)) _
        measurable_const hZm (fun _ => Or.inr rfl) hZb
      simp only [one_mul] at hI1 hE1 hE2
      rw [integral_neg, integral_neg] at hE2
      rw [hts] at hE1 hE2
      have hZae : ∀ᵐ ω ∂P, max 0 (min a (controlledRight Lv x π (tg T n j) ω)) =
          controlledRight Lv x π (tg T n j) ω := by
        filter_upwards [hgood] with ω hω
        have h := hω.1 _ ht0
        rw [min_eq_right h.2, max_eq_right h.1]
      have e1 : ∫ ω, linExt g (a + 1) s₁ (max 0 (min a (controlledRight Lv x π (tg T n j) ω)) +
          (Lv.X (tg T n (j + 1)).toNNReal ω - Lv.X (tg T n j).toNNReal ω)) ∂P =
          ∫ ω, Yf n j ω ∂P :=
        integral_congr_ae (by filter_upwards [hZae] with ω h; rw [hY, h])
      have e2 : ∫ ω, g (max 0 (min a (controlledRight Lv x π (tg T n j) ω))) ∂P =
          ∫ ω, g (controlledRight Lv x π (tg T n j) ω) ∂P :=
        integral_congr_ae (by filter_upwards [hZae] with ω h; rw [h])
      rw [e1, e2] at hE1 hE2
      have hIG : Integrable (fun ω => Yf n j ω) P :=
        hI1.congr (by filter_upwards [hZae] with ω h; rw [hY, h])
      refine ⟨hIG, ?_⟩
      simp only [hA]
      rw [integral_sub (hIG.const_mul _) ((hgV _ ht0).const_mul _), integral_const_mul,
        integral_const_mul]
      have he : Real.exp (-q * tg T n (j + 1)) =
          Real.exp (-q * tg T n j) * Real.exp (-(q * (T / n))) := by
        rw [← Real.exp_add, hsucc]; congr 1; ring
      have he1 : Real.exp (-q * tg T n j) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have he0 := Real.exp_pos (-q * tg T n j)
      rw [he, mul_assoc, ← mul_sub, abs_mul, abs_of_pos he0]
      refine (mul_le_of_le_one_left (abs_nonneg _) he1).trans ?_
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hAint : ∀ j ∈ Finset.range n, Integrable (Af n j) P := by
      intro j _
      have : Af n j = fun ω => Real.exp (-q * tg T n (j + 1)) * Yf n j ω -
          Real.exp (-q * tg T n j) * g (controlledRight Lv x π (tg T n j) ω) := funext (hA n j)
      rw [this]
      exact ((hj j).1.const_mul _).sub ((hgV _ (GridAux.tg_nonneg hT n j)).const_mul _)
    have hSint : Integrable (S n) P := hBint.mono' (hSae n) (hbound n)
    have hid : ∀ ω, Real.exp (-q * T) * g (controlledRight Lv x π T ω) =
        g (controlledRight Lv x π 0 ω) + ∑ j ∈ Finset.range n, Af n j ω + S n ω := by
      intro ω
      have htel : ∑ j ∈ Finset.range n, (Real.exp (-q * tg T n (j + 1)) *
          g (controlledRight Lv x π (tg T n (j + 1)) ω) -
          Real.exp (-q * tg T n j) * g (controlledRight Lv x π (tg T n j) ω)) =
          Real.exp (-q * T) * g (controlledRight Lv x π T ω) - g (controlledRight Lv x π 0 ω) :=
        (Finset.sum_range_sub (fun j => Real.exp (-q * tg T n j) *
          g (controlledRight Lv x π (tg T n j) ω)) n).trans
          (by simp [GridAux.tg_self hn0, GridAux.tg_zero])
      have hsplit : ∑ j ∈ Finset.range n, (Af n j ω + Real.exp (-q * tg T n (j + 1)) *
          (g (controlledRight Lv x π (tg T n (j + 1)) ω) - Yf n j ω)) =
          ∑ j ∈ Finset.range n, (Real.exp (-q * tg T n (j + 1)) *
            g (controlledRight Lv x π (tg T n (j + 1)) ω) -
            Real.exp (-q * tg T n j) * g (controlledRight Lv x π (tg T n j) ω)) :=
        Finset.sum_congr rfl (fun j _ => by rw [hA]; ring)
      rw [Finset.sum_add_distrib] at hsplit
      have hSn := hSdef n ω
      linarith
    have i1 : Integrable (fun ω => g (controlledRight Lv x π 0 ω)) P := hgV 0 le_rfl
    have i2 : Integrable (fun ω => ∑ j ∈ Finset.range n, Af n j ω) P :=
      integrable_finsetSum _ hAint
    have i12 : Integrable (fun ω => g (controlledRight Lv x π 0 ω) +
        ∑ j ∈ Finset.range n, Af n j ω) P := i1.add i2
    have hEq : ∫ ω, Real.exp (-q * T) * g (controlledRight Lv x π T ω) ∂P =
        ∫ ω, g (controlledRight Lv x π 0 ω) ∂P + ∑ j ∈ Finset.range n, ∫ ω, Af n j ω ∂P +
          ∫ ω, S n ω ∂P := by
      rw [integral_congr_ae (Eventually.of_forall hid), integral_add i12 hSint,
        integral_add i1 i2, integral_finsetSum _ hAint]
    rw [hEq, hV0]
    have hc : g x + ∑ j ∈ Finset.range n, ∫ ω, Af n j ω ∂P + ∫ ω, S n ω ∂P - g x -
        ∫ ω, S n ω ∂P = ∑ j ∈ Finset.range n, ∫ ω, Af n j ω ∂P := by ring
    rw [hc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => (hj j).2)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring_nf
    exact le_refl _
  exact le_of_tendsto ((tendsto_const_nhds.sub hDCT).abs) hper

end AvramDividend.BailOut.T1



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBZAux

open AvramDividend.BailOut

/-- `pathExt` of a monotone path starting at `0` is monotone. -/
lemma pathExt_monotone {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

lemma rightLim_pathExt_neg (A : ℝ≥0 → ℝ) {t : ℝ} (ht : t < 0) :
    Function.rightLim (pathExt A) t = 0 := by
  apply rightLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  simp [pathExt, hs.2]

lemma rightLim_pathExt_of_rightCont {A : ℝ≥0 → ℝ}
    (hA : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    Function.rightLim (pathExt A) t = A t.toNNReal := by
  apply rightLim_eq_of_tendsto
  have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[>] t) (𝓝[≥] t.toNNReal) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_le_toNNReal (le_of_lt hs)
  have h2 := (hA t.toNNReal).tendsto.comp h1
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : ¬ s < 0 := by simp only [mem_Ioi] at hs; linarith
  simp [pathExt, this]

/-- The pathMeasure of any path gives no mass to `(-∞, 0)`. -/
lemma pathMeasure_Iio_zero (A : ℝ≥0 → ℝ) : pathMeasure A (Iio 0) = 0 := by
  unfold pathMeasure
  split_ifs with h
  · have hbot : Tendsto h.stieltjesFunction atBot (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg A hs]
    rw [h.stieltjesFunction.measure_Iio hbot]
    have : Function.leftLim h.stieltjesFunction 0 = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg A hs]
    simp [this]
  · simp

/-- `e^{-qt} = ∫_t^∞ q e^{-qs} ds`, and the affine moments: `∫_0^∞ q e^{-qs}(a + b s) ds = a + b/q`. -/
lemma integral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    IntegrableOn (fun s => q * Real.exp (-q * s) * (a + b * s)) (Ioi t) ∧
    ∫ s in Ioi t, q * Real.exp (-q * s) * (a + b * s) =
      Real.exp (-q * t) * (a + b * t + b / q) := by
  set g : ℝ → ℝ := fun s => -(Real.exp (-q * s) * (a + b * s + b / q)) with hg
  have hderiv : ∀ x ∈ Ici t, HasDerivAt g (q * Real.exp (-q * x) * (a + b * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => Real.exp (-q * s)) (Real.exp (-q * x) * (-q)) x := by
      have := ((hasDerivAt_id x).const_mul (-q)).exp
      simpa using this
    have h2 : HasDerivAt (fun s => a + b * s + b / q) b x := by
      have := (((hasDerivAt_id x).const_mul b).const_add a).add_const (b / q)
      simpa using this
    have hqb : q * (b / q) = b := by field_simp
    refine (h1.mul h2).neg.congr_deriv ?_
    linear_combination (Real.exp (-q * x)) * hqb
  have hpos : ∀ x ∈ Ioi t, 0 ≤ q * Real.exp (-q * x) * (a + b * x) := by
    intro x hx
    have : a + b * x ≥ a + b * t := by
      have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
    exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have e1 : Tendsto (fun s : ℝ => s * Real.exp (-q * s)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hq)
      have h2 := this.div_const q
      simp only [zero_div] at h2
      apply h2.congr'
      filter_upwards with s
      simp only [Function.comp, id, pow_one]
      rw [show -(q * s) = -q * s by ring]
      field_simp
    have e2 : Tendsto (fun s : ℝ => Real.exp (-q * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)
      apply this.congr'
      filter_upwards with s
      simp [Function.comp]
    have := ((e2.mul_const (a + b / q)).add (e1.const_mul b)).neg
    simp only [zero_mul, mul_zero, add_zero, neg_zero] at this
    apply this.congr'
    filter_upwards with s
    simp only [hg]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp [hg]

lemma lintegral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (q * Real.exp (-q * s) * (a + b * s)) =
      ENNReal.ofReal (Real.exp (-q * t) * (a + b * t + b / q)) := by
  obtain ⟨hi, he⟩ := integral_Ioi_affine_exp hq a b t ha hb
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have : a + b * x ≥ a + b * t := by
    have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
  show 0 ≤ q * Real.exp (-q * x) * (a + b * x)
  exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)

/-- Discounted Stieltjes integral as a Lebesgue integral: if `F` vanishes on `(-∞,0)`, then
`∫ e^{-qt} dF(t) = ∫_0^∞ q e^{-qs} F(s) ds`. -/
theorem lintegral_exp_stieltjes (F : StieltjesFunction ℝ) (hF : ∀ t < 0, F t = 0)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂F.measure =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (q * Real.exp (-q * s) * F s) := by
  have hbot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    rw [hF s hs]
  have hleft0 : ∀ s ≤ 0, Function.leftLim F s = 0 := by
    intro s hs
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hF u (lt_of_lt_of_le hu hs)]
  have hIio : F.measure (Iio 0) = 0 := by
    rw [F.measure_Iio hbot, hleft0 0 le_rfl]; simp
  have hFnn : ∀ s, 0 ≤ F s := by
    intro s
    rcases lt_or_ge s 0 with h | h
    · rw [hF s h]
    · calc (0 : ℝ) = F (-1) := (hF (-1) (by norm_num)).symm
        _ ≤ F s := F.mono (by linarith)
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (q * Real.exp (-q * s)) with hgdef
  have hgm : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  -- step 1: rewrite e^{-qt} for t ≥ 0
  have hstep1 : ∀ᵐ t ∂F.measure, ENNReal.ofReal (Real.exp (-q * t)) =
      ∫⁻ s, (if t < s then g s else 0) := by
    have hae : ∀ᵐ t ∂F.measure, 0 ≤ t := by
      rw [ae_iff]; convert hIio using 2; ext; simp
    filter_upwards [hae] with t ht
    have h1 := lintegral_Ioi_affine_exp hq 1 0 t (by simp) le_rfl
    simp only [mul_one, zero_mul, add_zero, zero_div] at h1
    rw [← h1]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : t < s
    · simp [hs, indicator, hgdef]
    · simp [hs, indicator]
  rw [lintegral_congr_ae hstep1]
  have hmeas : Measurable (Function.uncurry fun (t s : ℝ) => if t < s then g s else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hgm.comp measurable_snd
    · exact measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ s, ∫⁻ t, (if t < s then g s else 0) ∂F.measure =
      g s * ENNReal.ofReal (Function.leftLim F s) := by
    intro s
    have : (fun t => if t < s then g s else 0) = (Iio s).indicator (fun _ => g s) := by
      funext t; simp [indicator]
    rw [this, lintegral_indicator_const measurableSet_Iio, F.measure_Iio hbot]
    simp
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hcount : ∀ᵐ s ∂(volume : Measure ℝ), Function.leftLim F s = F s := by
    have := F.countable_leftLim_ne.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [hcount] with s hs
  by_cases h0 : 0 < s
  · simp only [indicator, mem_Ioi, h0, if_true, hgdef, hs]
    rw [← ENNReal.ofReal_mul (by positivity)]
  · simp only [indicator, mem_Ioi, h0, if_false]
    rw [hleft0 s (not_lt.mp h0)]; simp

/-- The discounted Laplace–Stieltjes integral of a monotone path starting at `0`:
`∫_{[0,∞)} e^{-qt} dA_t = ∫_0^∞ q e^{-qs} A_{s+} ds`. -/
theorem discountedIntegral_eq {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) {q : ℝ}
    (hq : 0 < q) :
    discountedIntegral q A =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (q * Real.exp (-q * s) *
        Function.rightLim (pathExt A) s) := by
  have hm := pathExt_monotone hA h0
  unfold discountedIntegral pathMeasure
  rw [dif_pos hm]
  exact lintegral_exp_stieltjes hm.stieltjesFunction
    (fun t ht => by rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg A ht]) hq

end AvramDividend.BailOut.DBZAux



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBZAux

open AvramDividend.BailOut

/-- The drift-deficit path `S_s = d s - X_s`. -/
noncomputable def Sp (d : ℝ) (X : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun s => d * s - X s

/-- The deterministic dividend path `L_0 = 0`, `L_t = x + d t` for `t > 0`. -/
noncomputable def Ldet (x d : ℝ) : ℝ≥0 → ℝ := fun t => if t = 0 then 0 else x + d * t

/-- Pure-jump property, in the form of the Classical library. -/
def PJ (d : ℝ) (X : ℝ≥0 → ℝ) : Prop :=
  ∀ t : ℝ≥0, ((t : ℝ) * d - X t) - ∑' v : ℝ≥0,
    (if 0 < v ∧ v ≤ t then Function.leftLim X v - X v else 0) = 0

/-- jump of a path at `u` -/
noncomputable def jmp (S : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := S u - Function.leftLim S u

lemma leftLim_zero_nnreal (S : ℝ≥0 → ℝ) : Function.leftLim S 0 = S 0 := by
  apply leftLim_eq_of_eq_bot
  have : Iio (0 : ℝ≥0) = ∅ := by ext u; simp
  rw [this, nhdsWithin_empty]

lemma jmp_zero (S : ℝ≥0 → ℝ) : jmp S 0 = 0 := by
  simp [jmp, leftLim_zero_nnreal]

lemma jmp_nonneg {S : ℝ≥0 → ℝ} (hS : Monotone S) (u : ℝ≥0) : 0 ≤ jmp S u :=
  sub_nonneg.mpr (hS.leftLim_le le_rfl)

lemma jumps_sum_le {S : ℝ≥0 → ℝ} (hS : Monotone S) (F : Finset ℝ≥0) :
    ∀ t : ℝ≥0, ∑ u ∈ F, (if 0 < u ∧ u ≤ t then jmp S u else 0) ≤ S t - S 0 := by
  induction F using Finset.induction_on_max with
  | empty => intro t; simp only [Finset.sum_empty]; exact sub_nonneg.mpr (hS bot_le)
  | insert m F hlt ih =>
    intro t
    rw [Finset.sum_insert (fun h => lt_irrefl _ (hlt m h))]
    by_cases hm : 0 < m ∧ m ≤ t
    · rw [if_pos hm]
      have hF : ∑ u ∈ F, (if 0 < u ∧ u ≤ t then jmp S u else 0) ≤
          Function.leftLim S m - S 0 := by
        rcases F.eq_empty_or_nonempty with hFe | hFne
        · simp only [hFe, Finset.sum_empty]; exact sub_nonneg.mpr (hS.le_leftLim hm.1)
        · set t' := F.max' hFne
          have ht'm : t' < m := hlt _ (F.max'_mem hFne)
          have heq : ∑ u ∈ F, (if 0 < u ∧ u ≤ t then jmp S u else 0) =
              ∑ u ∈ F, (if 0 < u ∧ u ≤ t' then jmp S u else 0) := by
            apply Finset.sum_congr rfl
            intro u hu
            have h1 : u ≤ t' := F.le_max' u hu
            have h2 : u ≤ t := le_trans h1 (le_trans ht'm.le hm.2)
            simp [h1, h2]
          rw [heq]
          have := ih t'
          have h3 : S t' ≤ Function.leftLim S m := hS.le_leftLim ht'm
          linarith
      have h5 : S m ≤ S t := hS hm.2
      have hj : jmp S m = S m - Function.leftLim S m := rfl
      linarith
    · rw [if_neg hm, zero_add]; exact ih t

lemma summable_jumps {S : ℝ≥0 → ℝ} (hS : Monotone S) (t : ℝ≥0) :
    Summable (fun u : ℝ≥0 => if 0 < u ∧ u ≤ t then jmp S u else 0) := by
  apply summable_of_sum_le (c := S t - S 0)
  · intro u
    dsimp only
    split_ifs
    · exact jmp_nonneg hS u
    · exact le_rfl
  · intro F; exact jumps_sum_le hS F t

lemma leftLim_X_eq {d : ℝ} {X : ℝ≥0 → ℝ} (hS : Monotone (Sp d X)) {u : ℝ≥0} (hu : 0 < u) :
    Function.leftLim X u = d * u - Function.leftLim (Sp d X) u := by
  have hne : NeBot (𝓝[<] u) := nhdsWithin_Iio_neBot' ⟨0, hu⟩ le_rfl
  have := hne
  apply leftLim_eq_of_tendsto
  have h1 := hS.tendsto_leftLim u
  have h2 : Tendsto (fun s : ℝ≥0 => d * (s : ℝ)) (𝓝[<] u) (𝓝 (d * u)) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto u).mono_left nhdsWithin_le_nhds
  have := h2.sub h1
  apply this.congr
  intro s; simp [Sp]

lemma PJ_sum {d : ℝ} {X : ℝ≥0 → ℝ} (hS : Monotone (Sp d X)) (hPJ : PJ d X) (t : ℝ≥0) :
    Sp d X t = ∑' u : ℝ≥0, (if 0 < u ∧ u ≤ t then jmp (Sp d X) u else 0) := by
  have h := hPJ t
  have heq : (∑' v : ℝ≥0, (if 0 < v ∧ v ≤ t then Function.leftLim X v - X v else 0)) =
      ∑' u : ℝ≥0, (if 0 < u ∧ u ≤ t then jmp (Sp d X) u else 0) := by
    apply tsum_congr
    intro v
    by_cases hv : 0 < v ∧ v ≤ t
    · rw [if_pos hv, if_pos hv, leftLim_X_eq hS hv.1]
      simp only [jmp, Sp]; ring
    · rw [if_neg hv, if_neg hv]
  rw [← heq]
  simp only [Sp]
  linarith

lemma Sp_zero {d : ℝ} {X : ℝ≥0 → ℝ} (hX0 : X 0 = 0) : Sp d X 0 = 0 := by
  simp [Sp, hX0]

lemma Sp_rc {d : ℝ} {X : ℝ≥0 → ℝ} (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t) (t : ℝ≥0) :
    ContinuousWithinAt (Sp d X) (Ici t) t := by
  have h1 : ContinuousWithinAt (fun s : ℝ≥0 => d * (s : ℝ)) (Ici t) t :=
    (continuous_const.mul NNReal.continuous_coe).continuousWithinAt
  exact h1.sub (hXrc t)

lemma rightLim_pathExt_Sp {d : ℝ} {X : ℝ≥0 → ℝ} (hX0 : X 0 = 0)
    (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t) (t : ℝ) :
    Function.rightLim (pathExt (Sp d X)) t = Sp d X t.toNNReal := by
  rcases lt_or_ge t 0 with h | h
  · rw [rightLim_pathExt_neg _ h, Real.toNNReal_of_nonpos h.le, Sp_zero hX0]
  · exact rightLim_pathExt_of_rightCont (Sp_rc hXrc) h

/-- the purely atomic measure of the jumps of `S` -/
noncomputable def jumpMeasure (S : ℝ≥0 → ℝ) : Measure ℝ :=
  Measure.sum (fun u : ℝ≥0 => ENNReal.ofReal (jmp S u) • Measure.dirac (u : ℝ))

lemma jumpMeasure_apply (S : ℝ≥0 → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    jumpMeasure S B = ∑' u : ℝ≥0, ENNReal.ofReal (jmp S u) * B.indicator 1 (u : ℝ) := by
  simp [jumpMeasure, Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]

lemma pathMeasure_Iic_of_rc {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0)
    (hrc : ∀ t, ContinuousWithinAt A (Ici t) t) (b : ℝ) :
    pathMeasure A (Iic b) = ENNReal.ofReal (A b.toNNReal) := by
  have hm := pathExt_monotone hA h0
  unfold pathMeasure
  rw [dif_pos hm]
  have hbot : Tendsto hm.stieltjesFunction atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg A hs]
  rw [hm.stieltjesFunction.measure_Iic hbot, Monotone.stieltjesFunction_eq]
  rcases lt_or_ge b 0 with h | h
  · rw [rightLim_pathExt_neg A h, Real.toNNReal_of_nonpos h.le, h0]; simp
  · rw [rightLim_pathExt_of_rightCont hrc h, sub_zero]

lemma pathMeasure_Sp_eq {d : ℝ} {X : ℝ≥0 → ℝ} (hX0 : X 0 = 0)
    (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t) (hS : Monotone (Sp d X)) (hPJ : PJ d X) :
    pathMeasure (Sp d X) = jumpMeasure (Sp d X) := by
  have hIic : ∀ b : ℝ, pathMeasure (Sp d X) (Iic b) = jumpMeasure (Sp d X) (Iic b) := by
    intro b
    rw [pathMeasure_Iic_of_rc hS (Sp_zero hX0) (Sp_rc hXrc), jumpMeasure_apply _ measurableSet_Iic,
      PJ_sum hS hPJ b.toNNReal,
      ENNReal.ofReal_tsum_of_nonneg (fun u => by
        by_cases h : 0 < u ∧ u ≤ b.toNNReal <;> simp [h, jmp_nonneg hS u])
        (summable_jumps hS _)]
    apply tsum_congr
    intro u
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with hu | hu
    · subst hu; simp [jmp_zero]
    · by_cases hub : (u : ℝ) ≤ b
      · have : u ≤ b.toNNReal := (Real.le_toNNReal_iff_coe_le' hu).mpr hub
        have hu0 : (0 : ℝ≥0) < u := hu
        simp [indicator, hub, hu0, this]
      · have : ¬ u ≤ b.toNNReal := fun h => hub ((Real.le_toNNReal_iff_coe_le' hu).mp h)
        simp [indicator, hub, this]
  have hfin : ∀ b : ℝ, pathMeasure (Sp d X) (Iic b) ≠ ∞ := by
    intro b; rw [pathMeasure_Iic_of_rc hS (Sp_zero hX0) (Sp_rc hXrc)]; exact ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ioc' _ _ ?_ ?_
  · intro a b _
    rw [← Iic_sdiff_Iic]
    exact ne_top_of_le_ne_top (hfin b) (measure_mono sdiff_subset)
  · intro a b hab
    rw [← Iic_sdiff_Iic,
      measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
        (by rw [← hIic a]; exact hfin a), hIic a, hIic b]

lemma Ldet_monotone {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) : Monotone (Ldet x d) := by
  intro s t hst
  unfold Ldet
  by_cases hs : s = 0
  · rw [if_pos hs]
    split_ifs
    · exact le_rfl
    · positivity
  · have ht : t ≠ 0 := by
      intro h; apply hs; rw [h] at hst; exact le_antisymm hst bot_le
    rw [if_neg hs, if_neg ht]
    have : (s : ℝ) ≤ t := hst
    nlinarith

lemma Ldet_zero (x d : ℝ) : Ldet x d 0 = 0 := by simp [Ldet]

lemma rightLim_pathExt_Ldet (x d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Function.rightLim (pathExt (Ldet x d)) s = x + d * s := by
  apply rightLim_eq_of_tendsto
  have h : Tendsto (fun r : ℝ => x + d * r) (𝓝[>] s) (𝓝 (x + d * s)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto s).mono_left
      nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt hs hr
  have h1 : ¬ r < 0 := not_lt.mpr hr0.le
  have h2 : r.toNNReal ≠ 0 := by simpa using hr0
  simp [pathExt, Ldet, h1, h2, Real.coe_toNNReal _ hr0.le]

/-- The deterministic dividend path and a pure-jump path have mutually singular Stieltjes
measures. -/
theorem pathMeasure_Ldet_ms_Sp {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) {X : ℝ≥0 → ℝ}
    (hX0 : X 0 = 0) (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t) (hS : Monotone (Sp d X))
    (hPJ : PJ d X) :
    pathMeasure (Ldet x d) ⟂ₘ pathMeasure (Sp d X) := by
  set J : Set ℝ := (fun u : ℝ≥0 => (u : ℝ)) ''
    {u | 0 < u ∧ Function.leftLim (Sp d X) u ≠ Sp d X u} with hJ
  have hJc : J.Countable := by
    apply Countable.image
    apply Countable.mono _ hS.countable_not_continuousAt
    intro u hu hc
    exact hu.2 ((Monotone.continuousWithinAt_Iio_iff_leftLim_eq hS).1 hc.continuousWithinAt)
  refine ⟨J, hJc.measurableSet, ?_, ?_⟩
  · -- the deterministic path has no atoms at positive times
    have hm := pathExt_monotone (Ldet_monotone hx hd) (Ldet_zero x d)
    rw [← biUnion_of_singleton J]
    refine (measure_biUnion_null_iff hJc).2 ?_
    rintro v ⟨u, hu, rfl⟩
    have hv : (0 : ℝ) < u := hu.1
    unfold pathMeasure
    rw [dif_pos hm, StieltjesFunction.measure_singleton]
    have hF : ∀ s : ℝ, 0 ≤ s → hm.stieltjesFunction s = x + d * s := fun s hs => by
      rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_Ldet x d hs]
    have hleft : Function.leftLim hm.stieltjesFunction (u : ℝ) = x + d * u := by
      apply leftLim_eq_of_tendsto
      have h : Tendsto (fun r : ℝ => x + d * r) (𝓝[<] (u : ℝ)) (𝓝 (x + d * u)) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _).mono_left
          nhdsWithin_le_nhds
      apply h.congr'
      filter_upwards [Ioo_mem_nhdsLT hv] with r hr
      rw [hF r hr.1.le]
    rw [hF _ hv.le, hleft, sub_self, ENNReal.ofReal_zero]
  · rw [pathMeasure_Sp_eq hX0 hXrc hS hPJ, jumpMeasure_apply _ hJc.measurableSet.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro u
    by_cases huJ : (u : ℝ) ∈ J
    · simp [indicator, huJ]
    · have : ¬ (0 < u ∧ Function.leftLim (Sp d X) u ≠ Sp d X u) := fun h =>
        huJ ⟨u, h, rfl⟩
      have hj : jmp (Sp d X) u = 0 := by
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with hu | hu
        · subst hu; exact jmp_zero _
        · have : Function.leftLim (Sp d X) u = Sp d X u := by
            by_contra hne; exact this ⟨hu, hne⟩
          simp [jmp, this]
      simp [hj]

/-- `α + β = γ + δ`, `α ⟂ γ`, `β ⟂ δ` force `α = δ`. -/
theorem eq_of_add_eq_add_ms {α β γ δ : Measure ℝ} (h : α + β = γ + δ) (h1 : α ⟂ₘ γ)
    (h2 : β ⟂ₘ δ) : α = δ := by
  obtain ⟨E, hE, hαE, hγE⟩ := h1
  obtain ⟨E', hE', hβE', hδE'⟩ := h2
  set K := Eᶜ ∩ E' with hK
  have hA : ∀ s, (α + β) s = (γ + δ) s := fun s => by rw [h]
  have h3 : α (Eᶜ ∩ E'ᶜ) = 0 := by
    have := hA (Eᶜ ∩ E'ᶜ)
    simp only [Measure.add_apply] at this
    have h4 : γ (Eᶜ ∩ E'ᶜ) + δ (Eᶜ ∩ E'ᶜ) = 0 := by
      rw [measure_mono_null inter_subset_left hγE, measure_mono_null inter_subset_right hδE',
        add_zero]
    rw [h4] at this
    exact (add_eq_zero.mp this).1
  have h5 : δ (E ∩ E') = 0 := by
    have := hA (E ∩ E')
    simp only [Measure.add_apply] at this
    rw [measure_mono_null inter_subset_left hαE, measure_mono_null inter_subset_right hβE',
      add_zero] at this
    exact (add_eq_zero.mp this.symm).2
  have hαK : α = α.restrict K := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    rw [ae_iff]
    apply measure_mono_null (t := E ∪ (Eᶜ ∩ E'ᶜ))
    · intro y hy
      simp only [mem_setOf_eq, hK, mem_inter_iff, mem_compl_iff, not_and, not_not] at hy
      by_cases hyE : y ∈ E
      · exact Or.inl hyE
      · exact Or.inr ⟨hyE, fun h' => (hy hyE) |> fun h'' => absurd h' (by simpa using h'')⟩
    · exact measure_union_null hαE h3
  have hδK : δ = δ.restrict K := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    rw [ae_iff]
    apply measure_mono_null (t := (E ∩ E') ∪ E'ᶜ)
    · intro y hy
      simp only [mem_setOf_eq, hK, mem_inter_iff, mem_compl_iff, not_and, not_not] at hy
      by_cases hyE' : y ∈ E'
      · left; refine ⟨?_, hyE'⟩
        by_contra hyE; exact absurd hyE' (by simpa using hy hyE)
      · exact Or.inr hyE'
    · exact measure_union_null h5 hδE'
  have hβ0 : β.restrict K = 0 := Measure.restrict_eq_zero.mpr
    (measure_mono_null inter_subset_right hβE')
  have hγ0 : γ.restrict K = 0 := Measure.restrict_eq_zero.mpr
    (measure_mono_null inter_subset_left hγE)
  have := congrArg (fun μ : Measure ℝ => μ.restrict K) h
  simp only [Measure.restrict_add, hβ0, hγ0, add_zero, zero_add] at this
  rw [hαK, hδK, this]

/-- Pathwise identification: a pair `(L, R)` keeping `x + X` at zero with `dL ⟂ dR` has the
Stieltjes measures of the deterministic path and of the drift deficit. -/
theorem pathwise_identify {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) {X : ℝ≥0 → ℝ}
    (hX0 : X 0 = 0) (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t) (hS : Monotone (Sp d X))
    (hPJ : PJ d X) {Lp Rp : ℝ≥0 → ℝ} (hLm : Monotone Lp) (hL0 : Lp 0 = 0)
    (hRm : Monotone Rp) (hR0 : Rp 0 = 0) (hRrc : ∀ t, ContinuousWithinAt Rp (Ici t) t)
    (hV : ∀ t : ℝ, 0 ≤ t →
      x + X t.toNNReal - Function.rightLim (pathExt Lp) t + Rp t.toNNReal = 0)
    (hms : pathMeasure Lp ⟂ₘ pathMeasure Rp) :
    pathMeasure Lp = pathMeasure (Ldet x d) ∧ pathMeasure Rp = pathMeasure (Sp d X) := by
  have mL := pathExt_monotone hLm hL0
  have mR := pathExt_monotone hRm hR0
  have mS := pathExt_monotone hS (Sp_zero hX0)
  have mA := pathExt_monotone (Ldet_monotone hx hd) (Ldet_zero x d)
  have hid : mL.stieltjesFunction + mS.stieltjesFunction =
      mR.stieltjesFunction + mA.stieltjesFunction := by
    ext t
    simp only [StieltjesFunction.add_apply, Monotone.stieltjesFunction_eq]
    rcases lt_or_ge t 0 with h | h
    · simp [rightLim_pathExt_neg _ h]
    · rw [rightLim_pathExt_Sp hX0 hXrc, rightLim_pathExt_of_rightCont hRrc h,
        rightLim_pathExt_Ldet x d h]
      have := hV t h
      simp only [Sp, Real.coe_toNNReal _ h] at this ⊢
      linarith
  have hmeas : mL.stieltjesFunction.measure + mS.stieltjesFunction.measure =
      mR.stieltjesFunction.measure + mA.stieltjesFunction.measure := by
    rw [← StieltjesFunction.measure_add, ← StieltjesFunction.measure_add, hid]
  have eL : pathMeasure Lp = mL.stieltjesFunction.measure := by unfold pathMeasure; rw [dif_pos mL]
  have eR : pathMeasure Rp = mR.stieltjesFunction.measure := by unfold pathMeasure; rw [dif_pos mR]
  have eS : pathMeasure (Sp d X) = mS.stieltjesFunction.measure := by
    unfold pathMeasure; rw [dif_pos mS]
  have eA : pathMeasure (Ldet x d) = mA.stieltjesFunction.measure := by
    unfold pathMeasure; rw [dif_pos mA]
  have hAS := pathMeasure_Ldet_ms_Sp hx hd hX0 hXrc hS hPJ
  rw [eL, eR] at hms
  rw [eS, eA] at hAS
  refine ⟨?_, ?_⟩
  · rw [eL, eA]
    exact eq_of_add_eq_add_ms hmeas hms hAS.symm
  · rw [eR, eS]
    have h' : mS.stieltjesFunction.measure + mL.stieltjesFunction.measure =
        mA.stieltjesFunction.measure + mR.stieltjesFunction.measure := by
      rw [add_comm, hmeas, add_comm]
    exact (eq_of_add_eq_add_ms h' hAS.symm hms).symm

end AvramDividend.BailOut.DBZAux



/-!
# T1 module BVPure: in bounded variation the injections are purely discontinuous

If the triplet has bounded variation, then for a double-barrier policy `dR` is purely atomic:
`dR` gives no mass to the set of times where `R` does not jump.

Proof. BV and `¬ MonotonePaths` give drift `d > 0`; a.s. `X_t = d t - S_t` with `S` the
(pure-jump, nondecreasing) sum of jumps (Classical library via `classical_bridge`).
Pathwise (deterministic lemma `global_le`): `R - S` is nonincreasing on `[0, ∞)`.
Locally to the right of a time `u` with `V_{u+} > 0`, `R` is constant; to the right of a time
with `V_{u+} = 0`, `L` is constant and, at the last zero `τ` of `V` before `t`,
`R_τ - R_u = -d(τ - u) + S_τ - S_u`; at a jump of `R`, `V` vanishes and
`ΔR = ΔS - V_{τ-} ≤ ΔS`. A real-induction (supremum) argument globalizes.
Hence `dR ≤ dS` as measures; `dS` is carried by the countable jump set of `S`, on which `dR`
only charges jump times of `R`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.BVAux


/-- `V_t = x + d t - S_t - Lp_t + R_t` -/
def Vf (x d : ℝ) (S Lp R : ℝ → ℝ) (t : ℝ) : ℝ := x + d * t - S t - Lp t + R t

lemma Vf_tendsto_left {x d : ℝ} {S Lp R : ℝ → ℝ} (hS : Monotone S) (hLp : Monotone Lp)
    (hR : Monotone R) (w : ℝ) :
    Tendsto (Vf x d S Lp R) (𝓝[<] w)
      (𝓝 (x + d * w - Function.leftLim S w - Function.leftLim Lp w + Function.leftLim R w)) := by
  have hd : Tendsto (fun t : ℝ => d * t) (𝓝[<] w) (𝓝 (d * w)) :=
    ((continuous_const.mul continuous_id).tendsto w).mono_left nhdsWithin_le_nhds
  exact (((tendsto_const_nhds.add hd).sub (hS.tendsto_leftLim w)).sub
    (hLp.tendsto_leftLim w)).add (hR.tendsto_leftLim w)

lemma Vf_rc {x d : ℝ} {S Lp R : ℝ → ℝ} (hS : ∀ t, ContinuousWithinAt S (Ici t) t)
    (hLp : ∀ t, ContinuousWithinAt Lp (Ici t) t) (hR : ∀ t, ContinuousWithinAt R (Ici t) t)
    (t : ℝ) : ContinuousWithinAt (Vf x d S Lp R) (Ici t) t := by
  unfold Vf
  exact (((continuousWithinAt_const.add
    ((continuous_const.mul continuous_id).continuousWithinAt)).sub (hS t)).sub (hLp t)).add (hR t)

variable {x d a : ℝ} {S Lp R : ℝ → ℝ}

lemma jump_le (hS : Monotone S) (hLp : Monotone Lp) (hR : Monotone R) (ha : 0 < a)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ Vf x d S Lp R t)
    (hRj : ∀ w, 0 < w → R w ≠ Function.leftLim R w → Vf x d S Lp R w = 0)
    (hLj : ∀ w, 0 < w → Lp w ≠ Function.leftLim Lp w → Vf x d S Lp R w = a)
    {w : ℝ} (hw : 0 < w) :
    R w - Function.leftLim R w ≤ S w - Function.leftLim S w := by
  have hSj : Function.leftLim S w ≤ S w := hS.leftLim_le le_rfl
  by_cases h : R w = Function.leftLim R w
  · rw [h, sub_self]; linarith
  have hV := hRj w hw h
  have hLeq : Lp w = Function.leftLim Lp w := by
    by_contra h'
    have := hLj w hw h'
    rw [hV] at this; linarith
  have hlim : 0 ≤ x + d * w - Function.leftLim S w - Function.leftLim Lp w +
      Function.leftLim R w := by
    refine ge_of_tendsto (Vf_tendsto_left hS hLp hR w) ?_
    filter_upwards [Ioo_mem_nhdsLT hw] with y hy
    exact hV0 y hy.1.le
  unfold Vf at hV
  linarith

lemma local_step (hS : Monotone S) (hLp : Monotone Lp) (hR : Monotone R)
    (hSc : ∀ t, ContinuousWithinAt S (Ici t) t) (hLpc : ∀ t, ContinuousWithinAt Lp (Ici t) t)
    (hRc : ∀ t, ContinuousWithinAt R (Ici t) t) (ha : 0 < a) (hd : 0 ≤ d)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ Vf x d S Lp R t)
    (hRj : ∀ w, 0 < w → R w ≠ Function.leftLim R w → Vf x d S Lp R w = 0)
    (hR' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d S Lp R w ≠ 0) → R v = R u)
    (hL' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d S Lp R w ≠ a) → Lp v = Lp u)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ ε > 0, ∀ t, u ≤ t → t < u + ε → R t - R u ≤ S t - S u := by
  have hVc := Vf_rc (x := x) (d := d) hSc hLpc hRc u
  rcases (hV0 u hu).lt_or_eq with hpos | hzero
  · have hev : ∀ᶠ t in 𝓝[≥] u, 0 < Vf x d S Lp R t := hVc (Ioi_mem_nhds hpos)
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
    refine ⟨b - u, by linarith [mem_Ioi.mp hb], fun t hut htb => ?_⟩
    have : R t = R u := hR' u t hu hut (fun w hw => ne_of_gt (hsub ⟨le_of_lt hw.1, by
      have := hw.2; linarith⟩))
    rw [this, sub_self]; exact sub_nonneg.mpr (hS hut)
  · have hev : ∀ᶠ t in 𝓝[≥] u, Vf x d S Lp R t < a :=
      hVc (Iio_mem_nhds (by rw [← hzero]; exact ha))
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
    refine ⟨b - u, by linarith [mem_Ioi.mp hb], fun t hut htb => ?_⟩
    have hLc : ∀ y ∈ Icc u t, Lp y = Lp u := fun y hy =>
      hL' u y hu hy.1 (fun w hw => ne_of_lt (hsub ⟨le_of_lt hw.1, by linarith [hw.2, hy.2]⟩))
    set B := Icc u t ∩ {w | Vf x d S Lp R w = 0} with hBdef
    have huB : u ∈ B := ⟨⟨le_rfl, hut⟩, hzero.symm⟩
    have hBne : B.Nonempty := ⟨u, huB⟩
    have hBbdd : BddAbove B := ⟨t, fun w hw => hw.1.2⟩
    set τ := sSup B with hτdef
    have huτ : u ≤ τ := le_csSup hBbdd huB
    have hτt : τ ≤ t := csSup_le hBne (fun w hw => hw.1.2)
    have hRt : R t = R τ := hR' τ t (hu.trans huτ) hτt (fun w hw hVw =>
      absurd (le_csSup hBbdd ⟨⟨huτ.trans hw.1.le, hw.2⟩, hVw⟩) (not_le.mpr hw.1))
    have hVτ : Vf x d S Lp R τ = 0 := by
      by_contra hne
      have hτpos : 0 < Vf x d S Lp R τ := lt_of_le_of_ne (hV0 τ (hu.trans huτ)) (Ne.symm hne)
      have huτ' : u < τ := by
        rcases huτ.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne; rw [← h]; exact hzero.symm
      have hτ0 : 0 < τ := lt_of_le_of_lt hu huτ'
      set ℓ := x + d * τ - Function.leftLim S τ - Function.leftLim Lp τ + Function.leftLim R τ
      have hℓ : ℓ ≤ 0 := by
        by_contra hℓ
        push Not at hℓ
        have hev2 : ∀ᶠ y in 𝓝[<] τ, 0 < Vf x d S Lp R y :=
          (Vf_tendsto_left hS hLp hR τ) (Ioi_mem_nhds hℓ)
        obtain ⟨c, hc, hsub2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hev2
        obtain ⟨w, hwB, hcw⟩ := exists_lt_of_lt_csSup hBne hc
        have hwτ : w ≤ τ := le_csSup hBbdd hwB
        have hwτ' : w < τ := by
          rcases hwτ.lt_or_eq with h | h
          · exact h
          · exfalso; apply hne; rw [← h]; exact hwB.2
        have h0 : Vf x d S Lp R w = 0 := hwB.2
        have h1 : 0 < Vf x d S Lp R w := hsub2 ⟨hcw, hwτ'⟩
        linarith
      have hSj : Function.leftLim S τ ≤ S τ := hS.leftLim_le le_rfl
      have hLj : Function.leftLim Lp τ ≤ Lp τ := hLp.leftLim_le le_rfl
      by_cases hRe : R τ = Function.leftLim R τ
      · have : Vf x d S Lp R τ ≤ ℓ := by unfold Vf; simp only [ℓ]; linarith
        linarith
      · exact hne (hRj τ hτ0 hRe)
    have hLτ := hLc τ ⟨huτ, hτt⟩
    have hdτ : 0 ≤ d * (τ - u) := mul_nonneg hd (by linarith)
    have hSτ : S τ ≤ S t := hS hτt
    unfold Vf at hVτ hzero
    rw [hRt]
    nlinarith

lemma global_le (hS : Monotone S) (hLp : Monotone Lp) (hR : Monotone R)
    (hSc : ∀ t, ContinuousWithinAt S (Ici t) t) (hLpc : ∀ t, ContinuousWithinAt Lp (Ici t) t)
    (hRc : ∀ t, ContinuousWithinAt R (Ici t) t) (ha : 0 < a) (hd : 0 ≤ d)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ Vf x d S Lp R t)
    (hRj : ∀ w, 0 < w → R w ≠ Function.leftLim R w → Vf x d S Lp R w = 0)
    (hLj : ∀ w, 0 < w → Lp w ≠ Function.leftLim Lp w → Vf x d S Lp R w = a)
    (hR' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d S Lp R w ≠ 0) → R v = R u)
    (hL' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d S Lp R w ≠ a) → Lp v = Lp u)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) : R T - S T ≤ R s - S s := by
  set B := {t ∈ Icc s T | ∀ y ∈ Icc s t, R y - S y ≤ R s - S s} with hBdef
  have hsB : s ∈ B := ⟨⟨le_rfl, hsT⟩, fun y hy => by rw [le_antisymm hy.2 hy.1]⟩
  have hBne : B.Nonempty := ⟨s, hsB⟩
  have hBbdd : BddAbove B := ⟨T, fun w hw => hw.1.2⟩
  set m := sSup B with hmdef
  have hsm : s ≤ m := le_csSup hBbdd hsB
  have hmT : m ≤ T := csSup_le hBne (fun w hw => hw.1.2)
  have hlt : ∀ y, s ≤ y → y < m → R y - S y ≤ R s - S s := by
    intro y hsy hym
    obtain ⟨t, htB, hyt⟩ := exists_lt_of_lt_csSup hBne hym
    exact htB.2 y ⟨hsy, hyt.le⟩
  have hm : R m - S m ≤ R s - S s := by
    rcases hsm.eq_or_lt with h | h
    · rw [← h]
    · have hm0 : 0 < m := lt_of_le_of_lt hs h
      have ht : Tendsto (fun y => R y - S y) (𝓝[<] m)
          (𝓝 (Function.leftLim R m - Function.leftLim S m)) :=
        (hR.tendsto_leftLim m).sub (hS.tendsto_leftLim m)
      have hle : Function.leftLim R m - Function.leftLim S m ≤ R s - S s := by
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT h] with y hy
        exact hlt y hy.1.le hy.2
      have := jump_le hS hLp hR ha hV0 hRj hLj hm0
      linarith
  have hmB : m ∈ B := ⟨⟨hsm, hmT⟩, fun y hy => by
    rcases hy.2.lt_or_eq with h | h
    · exact hlt y hy.1 h
    · rw [h]; exact hm⟩
  rcases hmT.lt_or_eq with hmT' | hmT'
  · exfalso
    obtain ⟨ε, hε, hloc⟩ := local_step hS hLp hR hSc hLpc hRc ha hd hV0 hRj hR' hL' (hs.trans hsm)
    set t' := min (m + ε / 2) T with ht'
    have hmt' : m < t' := lt_min (by linarith) hmT'
    have ht'B : t' ∈ B := by
      refine ⟨⟨hsm.trans hmt'.le, min_le_right _ _⟩, fun y hy => ?_⟩
      rcases le_or_gt y m with hym | hym
      · exact hmB.2 y ⟨hy.1, hym⟩
      · have := hloc y hym.le (by
          have := hy.2; have := min_le_left (m + ε / 2) T; linarith)
        linarith
    have := le_csSup hBbdd ht'B
    linarith
  · rw [← hmT']; exact hm


open AvramDividend.BailOut AvramDividend.BailOut.DBZAux

/-- the Stieltjes function of a monotone path starting at `0` -/
lemma sf_eq {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) (t : ℝ) :
    (pathExt_monotone hA h0).stieltjesFunction t = Function.rightLim (pathExt A) t :=
  Monotone.stieltjesFunction_eq _ t

lemma pathMeasure_eq_sf {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    pathMeasure A = (pathExt_monotone hA h0).stieltjesFunction.measure := by
  unfold pathMeasure
  exact dif_pos (pathExt_monotone hA h0)

lemma sf_neg {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) {t : ℝ} (ht : t < 0) :
    (pathExt_monotone hA h0).stieltjesFunction t = 0 := by
  rw [sf_eq hA h0, rightLim_pathExt_neg A ht]

/-- carrier statements give the elementary interval/atom conditions -/
lemma interval_const {F : StieltjesFunction ℝ} {Z : Set ℝ} (hZ : F.measure Zᶜ = 0) {u v : ℝ}
    (huv : u ≤ v) (hsub : Ioc u v ⊆ Zᶜ) : F v = F u := by
  have h := measure_mono_null hsub hZ
  rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm (by linarith) (F.mono huv)

lemma atom_mem {F : StieltjesFunction ℝ} {Z : Set ℝ} (hZ : F.measure Zᶜ = 0) {w : ℝ}
    (hw : (F : ℝ → ℝ) w ≠ Function.leftLim F w) : w ∈ Z := by
  by_contra hwZ
  have h : F.measure {w} = 0 := measure_mono_null (by simpa using hwZ) hZ
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h
  have := F.mono.leftLim_le (le_refl w)
  exact hw (le_antisymm (by linarith) this)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma good_ae (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (hBV : Lv.triplet.BoundedVariation) :
    0 < Lv.triplet.drift ∧ ∀ᵐ ω ∂P, Monotone (Sp Lv.triplet.drift (fun s => Lv.X s ω)) ∧
      PJ Lv.triplet.drift (fun s => Lv.X s ω) := by
  obtain ⟨L, -, -, -, hX, -, hBVi, hdr, hSt, -, -, -, -⟩ := classical_bridge Lv
  have hdpos : 0 < Lv.triplet.drift := by
    by_contra h
    push Not at h
    exact hL.1 (Or.inr ⟨hBV, h⟩)
  have hLSt := hSt hL
  have hLBV := hBVi.mpr hBV
  refine ⟨hdpos, ?_⟩
  filter_upwards [hX, AvramDividend.Classical.bv_drift_deficit_ae_monotone_all_times L hLBV,
    AvramDividend.Classical.avram_redux11_original_BV_raw_removed_residual_zero_ae L hLSt hLBV]
    with ω h1 h2 h3
  refine ⟨?_, ?_⟩
  · have : Sp Lv.triplet.drift (fun s => Lv.X s ω) = fun t : ℝ≥0 => L.drift * (t : ℝ) - L.X t ω := by
      funext t; simp [Sp, hdr, h1]
    rw [this]; exact h2
  · intro t
    have h := h3 t
    simp only [h1, hdr] at h
    convert h using 4

/-- pathwise core -/
theorem pure_jump_path (x d a : ℝ) (ha : 0 < a) (hd : 0 ≤ d) (X L R : ℝ≥0 → ℝ)
    (hX0 : X 0 = 0) (hXrc : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hS : Monotone (Sp d X)) (hPJ : PJ d X)
    (hLm : Monotone L) (hRm : Monotone R) (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hRrc : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hV : ∀ t : ℝ, 0 ≤ t → Vpath x X L R t ∈ Icc 0 a)
    (hLc : pathMeasure L {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = a}ᶜ = 0)
    (hRc : pathMeasure R {t : ℝ | 0 ≤ t ∧ Vpath x X L R t = 0}ᶜ = 0) :
    pathMeasure R {u : ℝ | jumpAt R u = 0} = 0 := by
  set FS := (pathExt_monotone hS (Sp_zero hX0)).stieltjesFunction with hFS
  set FL := (pathExt_monotone hLm hL0).stieltjesFunction with hFL
  set FR := (pathExt_monotone hRm hR0).stieltjesFunction with hFR
  have hFRv : ∀ t : ℝ, (FR : ℝ → ℝ) t = pathExt R t := by
    intro t
    rw [hFR, sf_eq hRm hR0]
    rcases lt_or_ge t 0 with h | h
    · rw [rightLim_pathExt_neg R h]; simp [pathExt, h]
    · rw [rightLim_pathExt_of_rightCont hRrc h]; simp [pathExt, not_lt.mpr h]
  have hVeq : ∀ t : ℝ, 0 ≤ t → Vf x d FS FL FR t = Vpath x X L R t := by
    intro t ht
    unfold Vf Vpath
    rw [hFS, hFL, sf_eq hS (Sp_zero hX0), sf_eq hLm hL0, rightLim_pathExt_Sp hX0 hXrc t, hFRv t]
    simp only [Sp, pathExt, not_lt.mpr ht, if_false, Real.coe_toNNReal t ht]
    ring
  have hRm' := pathMeasure_eq_sf hRm hR0
  have hLm' := pathMeasure_eq_sf hLm hL0
  rw [hRm'] at hRc ⊢
  rw [hLm'] at hLc
  -- elementary hypotheses
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ Vf x d FS FL FR t := fun t ht => by
    rw [hVeq t ht]; exact (hV t ht).1
  have hRj : ∀ w, 0 < w → (FR : ℝ → ℝ) w ≠ Function.leftLim FR w → Vf x d FS FL FR w = 0 := by
    intro w hw hne
    have := atom_mem hRc hne
    rw [hVeq w hw.le]; exact this.2
  have hLj : ∀ w, 0 < w → (FL : ℝ → ℝ) w ≠ Function.leftLim FL w → Vf x d FS FL FR w = a := by
    intro w hw hne
    have := atom_mem hLc hne
    rw [hVeq w hw.le]; exact this.2
  have hR' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d FS FL FR w ≠ 0) →
      (FR : ℝ → ℝ) v = FR u := by
    intro u v hu huv hw
    refine interval_const hRc huv (fun w hwI hwZ => ?_)
    have hw0 : 0 ≤ w := hu.trans hwI.1.le
    exact hw w hwI (by rw [hVeq w hw0]; exact hwZ.2)
  have hL' : ∀ u v, 0 ≤ u → u ≤ v → (∀ w ∈ Ioc u v, Vf x d FS FL FR w ≠ a) →
      (FL : ℝ → ℝ) v = FL u := by
    intro u v hu huv hw
    refine interval_const hLc huv (fun w hwI hwZ => ?_)
    have hw0 : 0 ≤ w := hu.trans hwI.1.le
    exact hw w hwI (by rw [hVeq w hw0]; exact hwZ.2)
  have hglob : ∀ s T : ℝ, 0 ≤ s → s ≤ T → (FR : ℝ → ℝ) T - FS T ≤ FR s - FS s :=
    fun s T hs hsT => global_le FS.mono FL.mono FR.mono FS.right_continuous FL.right_continuous
      FR.right_continuous ha hd hV0 hRj hLj hR' hL' hs hsT
  -- G = FS - FR is a Stieltjes function
  have hFS0 : ∀ t : ℝ, t < 0 → (FS : ℝ → ℝ) t = 0 := fun t ht => sf_neg hS (Sp_zero hX0) ht
  have hFR0 : ∀ t : ℝ, t < 0 → (FR : ℝ → ℝ) t = 0 := fun t ht => sf_neg hRm hR0 ht
  have hG00 : (FS : ℝ → ℝ) 0 - FR 0 = 0 := by
    rw [hFS, sf_eq hS (Sp_zero hX0), rightLim_pathExt_Sp hX0 hXrc 0, hFRv 0]
    simp [Sp, pathExt, hX0, hR0]
  have hGmono : Monotone (fun t => (FS : ℝ → ℝ) t - FR t) := by
    intro y y' hyy
    rcases lt_or_ge y' 0 with h' | h'
    · simp [hFS0 y' h', hFR0 y' h', hFS0 y (lt_of_le_of_lt hyy h'), hFR0 y (lt_of_le_of_lt hyy h')]
    rcases lt_or_ge y 0 with h | h
    · simp only [hFS0 y h, hFR0 y h, sub_zero]
      have := hglob 0 y' le_rfl h'
      linarith
    · have := hglob y y' h hyy
      dsimp only
      linarith
  let G : StieltjesFunction ℝ :=
    { toFun := fun t => (FS : ℝ → ℝ) t - FR t
      mono' := hGmono
      right_continuous' := fun t => (FS.right_continuous t).sub (FR.right_continuous t) }
  have hsum : FS = FR + G := by
    ext t; simp [G]
  have hle : FR.measure ≤ FS.measure := by
    rw [hsum, StieltjesFunction.measure_add]
    exact Measure.le_add_right le_rfl
  have hSmeas : FS.measure = jumpMeasure (Sp d X) := by
    rw [← pathMeasure_eq_sf hS (Sp_zero hX0)]
    exact pathMeasure_Sp_eq hX0 hXrc hS hPJ
  -- the countable jump set of S
  set J : Set ℝ≥0 := {u | jmp (Sp d X) u ≠ 0} with hJ
  have hJc : J.Countable := by
    refine (hS.countable_not_continuousAt).mono (fun u hu => ?_)
    intro hcont
    have := (hS.continuousWithinAt_Iio_iff_leftLim_eq).1 hcont.continuousWithinAt
    exact hu (by simp [jmp, this])
  set D : Set ℝ := (fun u : ℝ≥0 => (u : ℝ)) '' J with hD
  have hDc : D.Countable := hJc.image _
  have hDm : MeasurableSet Dᶜ := hDc.measurableSet.compl
  have hDnull : FS.measure Dᶜ = 0 := by
    rw [hSmeas, jumpMeasure_apply _ hDm]
    refine ENNReal.tsum_eq_zero.mpr (fun u => ?_)
    by_cases hu : jmp (Sp d X) u = 0
    · simp [hu]
    · have : (u : ℝ) ∈ D := ⟨u, hu, rfl⟩
      simp [indicator, this]
  set C := {u : ℝ | jumpAt R u = 0}
  have hCD : FR.measure (C ∩ D) = 0 := by
    have hcnt : (C ∩ D).Countable := hDc.mono inter_subset_right
    rw [← Set.biUnion_of_singleton (C ∩ D), measure_biUnion_null_iff hcnt]
    intro y hy
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero]
    have hfun : (FR : ℝ → ℝ) = pathExt R := funext hFRv
    have := hy.1
    simp only [C, Set.mem_ofPred_eq, jumpAt] at this
    rw [hfun]; linarith
  refine le_antisymm ?_ bot_le
  calc FR.measure C ≤ FR.measure ((C ∩ D) ∪ Dᶜ) := measure_mono (fun y hy => by
          by_cases h : y ∈ D
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr h)
    _ ≤ FR.measure (C ∩ D) + FR.measure Dᶜ := measure_union_le _ _
    _ ≤ 0 + FS.measure Dᶜ := add_le_add (le_of_eq hCD) (hle _)
    _ = 0 := by rw [hDnull, zero_add]

end AvramDividend.BailOut.T1.BVAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem bv_pure_jump (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (hBV : Lv.triplet.BoundedVariation) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a)
    {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π) :
    ∀ᵐ ω ∂P, pathMeasure (fun t => π.R t ω) {u : ℝ | jumpAt (fun t => π.R t ω) u = 0} = 0 := by
  obtain ⟨hdpos, hgood⟩ := BVAux.good_ae Lv hL hBV
  obtain ⟨hpol, hdb⟩ := hπ
  obtain ⟨hLm, hRm, hL0, hR0, -, hRrc, -, -⟩ := hpol
  filter_upwards [hgood, hdb] with ω hω hdbω
  obtain ⟨-, hV, hLc, hRc, -⟩ := hdbω
  have hVeq : ∀ t : ℝ, Vpath x (fun s => Lv.X s ω) (fun s => π.L s ω) (fun s => π.R s ω) t =
      controlledRight Lv x π t ω := fun t => rfl
  exact BVAux.pure_jump_path x Lv.triplet.drift a ha hdpos.le (fun s => Lv.X s ω)
    (fun s => π.L s ω) (fun s => π.R s ω) (Lv.X_zero ω) (Lv.right_continuous ω) hω.1 hω.2
    (hLm ω) (hRm ω) (hL0 ω) (hR0 ω) (hRrc ω) (fun t ht => by rw [hVeq]; exact hV t ht)
    (by simpa only [hVeq] using hLc) (by simpa only [hVeq] using hRc)

end AvramDividend.BailOut.T1



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L1Aux

lemma W_intervalIntegrable (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable W volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact hx.1

lemma Wbar_continuousOn (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Wbar W) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval' (W_intervalIntegrable W hcont t ht)
    (left_mem_uIcc (a := (0:ℝ)) (b := t))
  rw [uIcc_of_le ht] at this
  exact this

lemma Wbar_hasDerivAt (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Wbar W) (W x) x := by
  have hca : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
  apply intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable W hcont x hx.le)
  · exact (hcont.mono (fun z hz => le_of_lt hz)).stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hca

lemma lemma1_core (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∀ a y, 0 < a → y ∈ Icc 0 a → Wbar W y / Wbar W a ≤ W y / W a := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- Step 1: Wbar t * W' t ≤ W t ^ 2
  have key : ∀ t, 0 < t → Wbar W t * deriv W t ≤ W t ^ 2 := by
    intro t ht
    set r := W t / deriv W t with hr
    have hφmono : MonotoneOn (fun x => W x * r - Wbar W x) (Icc 0 t) := by
      have hderφ : ∀ x ∈ Ioo 0 t,
          HasDerivAt (fun x => W x * r - Wbar W x) (deriv W x * r - W x) x := by
        intro x hx
        exact ((hWd x hx.1).mul_const r).sub (Wbar_hasDerivAt W hcont x hx.1)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · apply ContinuousOn.sub
        · exact (hcont.mono Icc_subset_Ici_self).mul continuousOn_const
        · exact Wbar_continuousOn W hcont t ht.le
      · rw [interior_Icc]
        intro x hx; exact (hderφ x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderφ x hx).deriv]
        have h1 := hratio x t hx.1 hx.2.le
        have h2 := hd x hx.1
        have : W x = deriv W x * (W x / deriv W x) := by field_simp
        rw [this]
        have : deriv W x * (W x / deriv W x) ≤ deriv W x * r :=
          mul_le_mul_of_nonneg_left h1 h2.le
        linarith
    have := hφmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only at this
    have hW0 : Wbar W 0 = 0 := by simp [Wbar]
    rw [hW0] at this
    have h0 : 0 ≤ W 0 * r := mul_nonneg (hnn 0) (div_pos (hpos t ht) (hd t ht)).le
    have hle : Wbar W t ≤ W t * r := by linarith
    have hdt := hd t ht
    calc Wbar W t * deriv W t ≤ W t * r * deriv W t := mul_le_mul_of_nonneg_right hle hdt.le
      _ = W t ^ 2 := by rw [hr]; field_simp
  -- Step 2: Wbar / W is monotone on (0, ∞)
  have hgmono : MonotoneOn (fun x => Wbar W x / W x) (Ioi 0) := by
    have hderg : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Wbar W x / W x)
        ((W x * W x - Wbar W x * deriv W x) / W x ^ 2) x := by
      intro x hx
      exact (Wbar_hasDerivAt W hcont x hx).div (hWd x hx) (hpos x hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx; exact (hderg x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hderg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hderg x hx).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have := key x hx
      nlinarith
  intro a y ha hy
  have hWa := hpos a ha
  have hWbara : 0 < Wbar W a := by
    have := key a ha
    -- Wbar W a > 0 since W > 0 on (0, a]
    unfold Wbar
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W_intervalIntegrable W hcont a ha.le)
      (fun z hz => hpos z hz.1) ha
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have := hgmono hy0 ha hy.2
    simp only at this
    rw [div_le_div_iff₀ hWbara hWa]
    rw [div_le_div_iff₀ (hpos y hy0) hWa] at this
    linarith
  · rw [← hy0]
    have : Wbar W 0 = 0 := by simp [Wbar]
    rw [this, zero_div]
    exact div_nonneg (hnn 0) hWa.le

end AvramDividend.BailOut.L1Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

lemma Zq_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zq q W) (q * W x) x := by
  unfold Zq
  exact ((Wbar_hasDerivAt W hcont x hx).const_mul q).const_add 1

lemma Zq_continuousOn (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Zq q W) (Icc 0 t) := by
  unfold Zq
  exact continuousOn_const.add (continuousOn_const.mul (Wbar_continuousOn W hcont t ht))

lemma Zbar_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zbar q W) (Zq q W x) x := by
  unfold Zbar
  have hii : IntervalIntegrable (Zq q W) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]; exact Zq_continuousOn q W hcont x hx.le
  have hcOn : ContinuousOn (Zq q W) (Ioi 0) := fun z hz =>
    (Zq_hasDerivAt q W hcont z hz).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hii
    (hcOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (Zq_hasDerivAt q W hcont x hx).continuousAt

/-- For `0 < y < d*`, `G(y) > 0`. -/
lemma Gfun_pos_below (q φ : ℝ) (W : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (hlt : ENNReal.ofReal y < dStar q φ W) : 0 < Gfun q φ W y := by
  by_contra h
  push Not at h
  have : dStar q φ W ≤ ENNReal.ofReal y := by
    unfold dStar
    exact iInf₂_le_of_le y hy (iInf_le_of_le h le_rfl)
  exact absurd hlt (not_lt.2 this)

/-- `G` is continuous at every `a > 0` given continuity of `W'` on `(0,∞)`. -/
lemma Gfun_continuousAt (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (a : ℝ) (ha : 0 < a) :
    ContinuousAt (Gfun q φ W) a := by
  unfold Gfun
  have h1 : ContinuousAt (Zq q W) a := (Zq_hasDerivAt q W hcont a ha).continuousAt
  have h2 : ContinuousAt (deriv W) a := hdc.continuousAt (Ioi_mem_nhds ha)
  have h3 : ContinuousAt W a := hcont.continuousAt (Ici_mem_nhds ha)
  exact ((continuousAt_const.mul h1).sub continuousAt_const).mul h2 |>.sub
    (continuousAt_const.mul (h3.pow 2))

/-- If `0 < d* < ∞` then `G(d*) ≥ 0`. -/
lemma Gfun_dStar_nonneg (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : 0 ≤ Gfun q φ W (dStar q φ W).toReal := by
  set a := (dStar q φ W).toReal with ha
  have hc := (Gfun_continuousAt q φ W hcont hdc a hpos).continuousWithinAt (s := Iio a)
  have hev : ∀ᶠ y in 𝓝[<] a, 0 < Gfun q φ W y := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    apply Gfun_pos_below q φ W y hy.1
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hy.2
  exact ge_of_tendsto hc (hev.mono fun y hy => hy.le)

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Derivative of the candidate `v̄_a` (for `a > 0`, `W(a) > 0`). -/
lemma vbar_hasDerivAt (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (a : ℝ) (ha : 0 < a) (hWa : 0 < W a) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vbar Lv q φ W a)
      (if x ≤ a then φ * Zq q W x + q * W x * ((1 - φ * Zq q W a) / (q * W a)) else 1) x := by
  set K := (1 - φ * Zq q W a) / (q * W a) with hK
  set g1 : ℝ → ℝ := fun x => φ * (Zbar q W x + Lv.psiDerivZero / q) + Zq q W x * K with hg1
  set g2 : ℝ → ℝ := fun x => x - a + g1 a with hg2
  have hf1 : ∀ x, x ≤ a → vbar Lv q φ W a x = g1 x := fun x hx => by
    simp only [vbar, if_pos hx, hg1, hK]
  have hf2 : ∀ x, a ≤ x → vbar Lv q φ W a x = g2 x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · simp only [vbar, if_neg (not_le.2 h), hg2, hg1, hK]
    · subst h; simp only [vbar, le_refl, if_true, hg2, hg1, hK]; ring
  have hd1 : ∀ x, 0 < x → HasDerivAt g1 (φ * Zq q W x + q * W x * K) x := fun x hx => by
    have := (((Zbar_hasDerivAt q W hcont x hx).add_const (Lv.psiDerivZero / q)).const_mul φ).add
      ((Zq_hasDerivAt q W hcont x hx).mul_const K)
    exact this
  have hd2 : ∀ x, HasDerivAt g2 1 x := fun x => by
    simpa [hg2] using ((hasDerivAt_id x).sub_const a).add_const (g1 a)
  rcases lt_trichotomy x a with hxa | hxa | hxa
  · rw [if_pos hxa.le]
    apply (hd1 x hx).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy using hf1 y (le_of_lt hy)
  · subst hxa
    rw [if_pos le_rfl]
    have h1 : φ * Zq q W x + q * W x * K = 1 := by
      rw [hK]; field_simp; ring
    rw [h1]
    have hl : HasDerivWithinAt (vbar Lv q φ W x) 1 (Iic x) x := by
      have := (hd1 x hx).hasDerivWithinAt (s := Iic x)
      rw [h1] at this
      exact this.congr (fun y hy => hf1 y hy) (hf1 x le_rfl)
    have hr : HasDerivWithinAt (vbar Lv q φ W x) 1 (Ici x) x :=
      (hd2 x).hasDerivWithinAt.congr (fun y hy => hf2 y hy) (hf2 x le_rfl)
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 hxa)]
    apply (hd2 x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxa] with y hy using hf2 y (le_of_lt hy)

/-- Analytic core of Lemma 3(iv). -/
lemma vbar_concave_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ConcaveOn ℝ (Ioi 0) (vbar Lv q φ W (dStar q φ W).toReal) := by
  set a := (dStar q φ W).toReal with ha_def
  rcases (ENNReal.toReal_nonneg (a := dStar q φ W)).lt_or_eq with ha | ha
  · -- 0 < a: then d* is finite
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG := Gfun_dStar_nonneg q φ W hcont hdc hfin ha
    rw [← ha_def] at hG ha
    have hWa := hpos a ha
    have hWda := hd a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    -- D antitone on (0, a]
    have hanti1 : AntitoneOn (fun x => φ * Zq q W x + q * W x * K) (Ioc 0 a) := by
      have hd1 : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => φ * Zq q W x + q * W x * K)
          (φ * (q * W x) + q * deriv W x * K) x := fun x hx => by
        have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
          (((hWd x hx).const_mul q).mul_const K)
        exact this
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      · intro x hx; exact (hd1 x hx.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]; intro x hx
        exact (hd1 x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]; intro x hx
        rw [(hd1 x hx.1).deriv]
        have hWx := hpos x hx.1
        have hWdx := hd x hx.1
        have hr := hratio x a hx.1 hx.2.le
        rw [div_le_div_iff₀ hWdx hWda] at hr
        -- G(a) ≥ 0 : (φ Z(a) - 1) W'(a) ≥ φ q W(a)^2
        unfold Gfun at hG
        have hqK : q * K = (1 - φ * Zq q W a) / W a := by
          rw [hK]; field_simp
        have e : φ * (q * W x) + q * deriv W x * K
            = (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) / W a := by
          rw [show q * deriv W x * K = deriv W x * (q * K) by ring, hqK]
          field_simp; ring
        rw [e]
        apply div_nonpos_of_nonpos_of_nonneg _ hWa.le
        -- φ q W x W a * W'a ≤ φ q W a^2 W'x ≤ (φZa-1) W'a W'x
        have h1 : φ * q * W x * W a * deriv W a ≤ φ * q * W a ^ 2 * deriv W x := by
          have := mul_le_mul_of_nonneg_left hr (show 0 ≤ φ * q * W a by positivity)
          nlinarith
        have h2 : φ * q * W a ^ 2 * deriv W x ≤ (φ * Zq q W a - 1) * deriv W a * deriv W x :=
          mul_le_mul_of_nonneg_right (by linarith) hWdx.le
        have h3 : (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) * deriv W a ≤ 0 := by
          nlinarith
        by_contra hc
        push Not at hc
        have := mul_pos hc hWda
        linarith
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    have hanti : AntitoneOn D (Ioi 0) := by
      intro x hx y hy hxy
      simp only [hD]
      by_cases hya : y ≤ a
      · rw [if_pos hya, if_pos (hxy.trans hya)]
        exact hanti1 ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hxy
      · rw [if_neg hya]
        by_cases hxa : x ≤ a
        · rw [if_pos hxa, ← hDa]
          exact hanti1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
        · rw [if_neg hxa]
    apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hder x hx).deriv, (hder y hy).deriv]
      exact hanti hx hy hxy
  · -- a = 0: v̄_0 is affine on (0, ∞)
    have ha0 : a = 0 := by rw [ha_def]; exact ha.symm
    rw [ha0]
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hx' : ¬ x ≤ 0 := not_le.2 hx
    have hy' : ¬ y ≤ 0 := not_le.2 hy
    have hxy : ¬ s * x + t * y ≤ 0 := not_le.2 ((convex_Ioi (0:ℝ)) hx hy hs ht hst)
    simp only [smul_eq_mul]
    simp only [vbar, if_neg hx', if_neg hy', if_neg hxy]
    apply le_of_eq
    have : t = 1 - s := by linarith
    subst this; ring

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma W_ii (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (a b : ℝ) : IntervalIntegrable W volume a b := by
  have h0 : ∀ t, IntervalIntegrable W volume 0 t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact W_intervalIntegrable W hcont t ht
    · rw [intervalIntegrable_iff, uIoc_of_ge ht.le]
      have h1 : IntegrableOn W (Ioo t 0) volume :=
        (integrableOn_zero).congr_fun (fun y hy => (hneg y hy.2).symm) measurableSet_Ioo
      have h2 : IntegrableOn W {0} volume := by
        rw [integrableOn_singleton_iff]; right; simp
      rw [← Ioo_union_right ht]
      exact h1.union h2
  exact (h0 a).symm.trans (h0 b)

lemma Wbar_nonpos (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Wbar W y = 0 := by
  unfold Wbar
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0:ℝ) y → W x = (fun _ => (0:ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with x hx hmem
    rw [uIoc_of_ge hy] at hmem
    have hx0 : x ≠ 0 := hx
    exact hneg x (lt_of_le_of_ne hmem.2 hx0)
  rw [intervalIntegral.integral_congr_ae h]
  simp

lemma Zq_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zq q W y = 1 := by
  unfold Zq; rw [Wbar_nonpos W hneg y hy]; ring

lemma Zbar_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zbar q W y = y := by
  unfold Zbar
  have : Set.EqOn (Zq q W) (fun _ => (1:ℝ)) (uIcc 0 y) := by
    intro x hx
    rw [uIcc_of_ge hy] at hx
    exact Zq_nonpos q W hneg x hx.2
  rw [intervalIntegral.integral_congr this]
  simp

lemma Wbar_continuous (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Wbar W) :=
  intervalIntegral.continuous_primitive (W_ii W hcont hneg) 0

lemma Zq_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zq q W) := by
  unfold Zq
  exact continuous_const.add (continuous_const.mul (Wbar_continuous W hcont hneg))

lemma Zbar_hasDerivAt' (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (x : ℝ) : HasDerivAt (Zbar q W) (Zq q W x) x :=
  ((Zq_continuous q W hcont hneg).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Zbar_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zbar q W) :=
  continuous_iff_continuousAt.2 fun x => (Zbar_hasDerivAt' q W hcont hneg x).continuousAt

lemma Wbar_nonneg (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Wbar W y := by
  unfold Wbar
  exact intervalIntegral.integral_nonneg hy (fun x _ => hnn x)

/-- `G(d*) = 0` when `0 < d* < ∞`. -/
lemma Gfun_dStar_eq_zero (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : Gfun q φ W (dStar q φ W).toReal = 0 := by
  set a := (dStar q φ W).toReal with ha
  refine le_antisymm ?_ (Gfun_dStar_nonneg q φ W hcont hdc hfin hpos)
  by_contra hG
  push Not at hG
  have hc := Gfun_continuousAt q φ W hcont hdc a hpos
  have hev : ∀ᶠ y in 𝓝 a, 0 < Gfun q φ W y := hc.eventually (lt_mem_nhds hG)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : dStar q φ W < ENNReal.ofReal (a + δ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ha]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hd : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
  rw [hd] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
  obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
  have hya : a ≤ y := by
    have : dStar q φ W ≤ ENNReal.ofReal y := by
      unfold dStar; exact iInf₂_le_of_le y hy0 (iInf_le_of_le hGy le_rfl)
    rw [ha]
    exact ENNReal.toReal_le_of_le_ofReal hy0.le this
  have hyd : y < a + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hy''
  have : dist y a < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact absurd hGy (not_le.2 (hδb this))

/-- The first four properties of `vbar_dstar_props`. -/
theorem vbar_props_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    Continuous (vbar Lv q φ W (dStar q φ W).toReal) ∧
      (∀ x : ℝ, x ≤ 0 → vbar Lv q φ W (dStar q φ W).toReal x =
        vbar Lv q φ W (dStar q φ W).toReal 0 + φ * x) ∧
      ContDiffOn ℝ 2 (vbar Lv q φ W (dStar q φ W).toReal) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
        deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) := by
  have hconc := vbar_concave_core Lv q φ hq hφ W hcont hpos hd hdc hratio
  set a := (dStar q φ W).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hZqc := Zq_continuous q W hcont hneg
  have hZbc := Zbar_continuous q W hcont hneg
  -- continuity
  have hC : Continuous (vbar Lv q φ W a) := by
    unfold vbar
    apply Continuous.if_le
    · exact (continuous_const.mul (hZbc.add continuous_const)).add
        (hZqc.mul continuous_const)
    · exact (continuous_id.sub continuous_const).add continuous_const
    · exact continuous_id
    · exact continuous_const
    · intro x hx; rw [hx]; ring
  -- linear part
  have hlin : ∀ x : ℝ, x ≤ 0 → vbar Lv q φ W a x = vbar Lv q φ W a 0 + φ * x := by
    intro x hx
    have hxa : x ≤ a := hx.trans ha0
    simp only [vbar, if_pos hxa, if_pos ha0, Zbar_nonpos q W hneg x hx,
      Zq_nonpos q W hneg x hx, Zbar_nonpos q W hneg 0 le_rfl, Zq_nonpos q W hneg 0 le_rfl]
    ring
  refine ⟨hC, hlin, ?_⟩
  rcases ha0.lt_or_eq with ha | ha
  · -- case a > 0
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [ha_def, h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG : Gfun q φ W a = 0 := Gfun_dStar_eq_zero q φ W hcont hdc hfin ha
    have hWa := hpos a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hdv : ∀ x, 0 < x → deriv (vbar Lv q φ W a) x = D x := fun x hx => (hder x hx).deriv
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    set g : ℝ → ℝ := fun x => φ * Zq q W x + q * W x * K with hg
    set e : ℝ → ℝ := fun x => φ * (q * W x) + q * deriv W x * K with he
    have hgd : ∀ x, 0 < x → HasDerivAt g (e x) x := fun x hx => by
      have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
        (((hWd x hx).const_mul q).mul_const K)
      exact this
    have hea : e a = 0 := by
      have h1 : e a = -(Gfun q φ W a) / W a := by
        simp only [he, Gfun, hK]; field_simp; ring
      rw [h1, hG]; simp
    set E : ℝ → ℝ := fun x => if x ≤ a then e x else 0 with hE
    have hDE : ∀ x, 0 < x → HasDerivAt D (E x) x := by
      intro x hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · simp only [hE, if_pos hxa.le]
        apply (hgd x hx).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hD, hg, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx ⊢
        simp only [hE, if_pos le_rfl, hea]
        have hl : HasDerivWithinAt D 0 (Iic a) a := by
          have := (hgd a hx).hasDerivWithinAt (s := Iic a)
          rw [hea] at this
          exact this.congr (fun y hy => by simp only [hD, hg, if_pos (show y ≤ a from hy)])
            (by simp only [hD, hg, if_pos le_rfl])
        have hr : HasDerivWithinAt D 0 (Ici a) a := by
          have := (hasDerivAt_const a (1:ℝ)).hasDerivWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hD, if_neg (not_le.2 h)]
            · subst h; simp only [hD, if_pos le_rfl]; exact hDa
          · simp only [hD, if_pos le_rfl]; exact hDa
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · simp only [hE, if_neg (not_le.2 hxa)]
        apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hD, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hec : ∀ x, 0 < x → ContinuousAt e x := fun x hx => by
      have h1 : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
      have h2 : ContinuousAt (deriv W) x := hdc.continuousAt (Ioi_mem_nhds hx)
      simp only [he]
      exact (continuousAt_const.mul (continuousAt_const.mul h1)).add
        ((continuousAt_const.mul h2).mul continuousAt_const)
    have hEc : ContinuousOn E (Ioi 0) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hx' : 0 < x := hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · apply (hec x hx').congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hE, he, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx' ⊢
        have hl : ContinuousWithinAt E (Iic a) a := by
          have := (hec a hx').continuousWithinAt (s := Iic a)
          exact this.congr (fun y hy => by simp only [hE, he, if_pos (show y ≤ a from hy)])
            (by simp only [hE, he, if_pos le_rfl])
        have hr : ContinuousWithinAt E (Ici a) a := by
          have := (continuousAt_const (x := a) (y := (0:ℝ))).continuousWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hE, if_neg (not_le.2 h)]
            · subst h; simp only [hE, if_pos le_rfl, hea]
          · simp only [hE, if_pos le_rfl, hea]
        have := hl.union hr
        rwa [Iic_union_Ici, continuousWithinAt_univ] at this
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hE, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hD1 : ContDiffOn ℝ 1 D (Ioi 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hDE x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hEc.congr (fun x hx => (hDE x hx).deriv)
    refine ⟨?_, ?_⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hD1.congr (fun x hx => hdv x hx)
    · intro x hx
      have hanti := hconc.antitoneOn_deriv (fun y hy => (hder y hy).differentiableAt)
      constructor
      · by_cases hxa : x ≤ a
        · have := hanti hx (show (0:ℝ) < a from ha) hxa
          rw [hdv a ha] at this
          simp only [hD, if_pos le_rfl] at this
          rw [hDa] at this
          exact this
        · rw [hdv x hx]; simp only [hD, if_neg hxa]; exact le_rfl
      · -- deriv ≤ φ: limit at 0+
        have hKneg : K ≤ 0 := by
          rw [hK]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          have : 1 ≤ Zq q W a := by
            unfold Zq; have := Wbar_nonneg W hnn a ha.le; nlinarith
          nlinarith
        have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          have h1 : ContinuousWithinAt W (Ioi 0) 0 :=
            (hcont 0 (Set.mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
          have h2 : ContinuousAt (Zq q W) 0 := hZqc.continuousAt
          simp only [hg]
          exact ((continuousAt_const.mul h2).continuousWithinAt.add
            ((continuousWithinAt_const.mul h1).mul continuousWithinAt_const))
        have hg0 : g 0 ≤ φ := by
          simp only [hg, Zq_nonpos q W hneg 0 le_rfl]
          have : q * W 0 * K ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (hnn 0)) hKneg
          linarith
        have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), deriv (vbar Lv q φ W a) x ≤ g y := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx ha)] with y hy
          have hy0 : 0 < y := hy.1
          have hyx : y ≤ x := hy.2.le.trans (min_le_left _ _)
          have hya : y ≤ a := hy.2.le.trans (min_le_right _ _)
          have := hanti hy0 hx hyx
          rw [hdv y hy0] at this
          simp only [hD, if_pos hya] at this
          exact this
        exact (ge_of_tendsto hlim hev).trans hg0
  · -- case a = 0: affine on (0, ∞)
    rw [← ha]
    set c := φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
      Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0)) with hc
    have heq : ∀ x, 0 < x → vbar Lv q φ W 0 x = x - 0 + c := fun x hx => by
      simp only [vbar, if_neg (not_le.2 hx), hc]
    have hderiv : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W 0) 1 x := fun x hx => by
      have : HasDerivAt (fun y : ℝ => y - 0 + c) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const (0:ℝ)).add_const c
      apply this.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y hy
    refine ⟨?_, fun x hx => ?_⟩
    · have : ContDiffOn ℝ 2 (fun y : ℝ => y - 0 + c) (Ioi 0) := by fun_prop
      exact this.congr (fun x hx => heq x hx)
    · rw [(hderiv x hx).deriv]; exact ⟨le_rfl, hφ.le⟩

end AvramDividend.BailOut.VPAux



/-!
# T1 module Scale: analytic facts for `f_L = Z/(qW(a))` and `f_R = -Z̄ - ψ'/q + Z(a) Z/(qW(a))`

Both are affine on `(-∞, 0]` (slopes `0` and `-1`; `Z = 1`, `Z̄(y) = y` there), continuous,
`C²` on `(0, ∞)` (`Z' = qW`, `Z'' = qW'`, `Z̄' = Z`; `W` is `C¹` on `(0, ∞)` by
`scale_basic_facts`), have right derivative limits at `0`
(`f_L' = W/W(a) → W(0)/W(a)`, `f_R' = -Z + Z(a) W/W(a) → -1 + Z(a) W(0)/W(a)`), slopes at `a`
(`f_L'(a) = 1`, `f_R'(a) = 0`), and are `q`-harmonic on `(0, ∞)`:
`(Γ - q) f = 0` (linear combinations of `VP_Zq_harmonic` and `VP_Zbar_harmonic`, the generator
being linear on functions twice differentiable at the point with integrable jump integrands).
In unbounded variation `W(0) = 0` (Classical `chat04` lemma via `classical_bridge`, as in
`Solutions/L2main.lean`), so the right slopes at `0` equal the left slopes.
Imports for phase 2: `Theorems.Thm_AvramDividend_BailOut_scale_basic_facts`,
`..._VP_Zq_harmonic`, `..._VP_Zbar_harmonic`, `Solutions.ScaleCalc`, `Solutions.VPcore`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal


namespace AvramDividend.BailOut.T1.ScAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc
  AvramDividend.BailOut.VPAux

lemma iter2 (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- linearity of the generator integrand / generator for `α F + β G + γ` -/
lemma gen_lin (T : LevyTriplet) (F G : ℝ → ℝ) (α β γ y : ℝ)
    (hF : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ F z) (hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G z)
    (hF2 : DifferentiableAt ℝ (deriv F) y) (hG2 : DifferentiableAt ℝ (deriv G) y)
    (hIF : Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0)) T.ν)
    (hIG : Integrable (fun z => G (y + z) - G y - (if |z| < 1 then deriv G y * z else 0)) T.ν) :
    Integrable (fun z => (fun w => α * F w + β * G w + γ) (y + z) - (fun w => α * F w + β * G w + γ) y -
        (if |z| < 1 then deriv (fun w => α * F w + β * G w + γ) y * z else 0)) T.ν ∧
      generator T (fun w => α * F w + β * G w + γ) y = α * generator T F y + β * generator T G y := by
  have hd : deriv (fun w => α * F w + β * G w + γ) =ᶠ[𝓝 y] fun w => α * deriv F w + β * deriv G w := by
    filter_upwards [hF, hG] with z hz1 hz2
    have := ((hz1.hasDerivAt.const_mul α).add (hz2.hasDerivAt.const_mul β)).add_const γ
    exact this.deriv
  have hdy : deriv (fun w => α * F w + β * G w + γ) y = α * deriv F y + β * deriv G y := hd.eq_of_nhds
  have hd2 : deriv (deriv (fun w => α * F w + β * G w + γ)) y =
      α * deriv (deriv F) y + β * deriv (deriv G) y := by
    rw [hd.deriv_eq]
    exact ((hF2.hasDerivAt.const_mul α).add (hG2.hasDerivAt.const_mul β)).deriv
  have hint : (fun z => (fun w => α * F w + β * G w + γ) (y + z) - (fun w => α * F w + β * G w + γ) y -
        (if |z| < 1 then deriv (fun w => α * F w + β * G w + γ) y * z else 0)) =
      fun z => α * (F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0)) +
        β * (G (y + z) - G y - (if |z| < 1 then deriv G y * z else 0)) := by
    funext z
    rw [hdy]
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [hint]; exact (hIF.const_mul α).add (hIG.const_mul β)
  · unfold generator
    rw [iter2, iter2, iter2, hd2, hint, hdy, integral_add (hIF.const_mul α) (hIG.const_mul β),
      integral_const_mul, integral_const_mul]
    ring


lemma gen_lin' (T : LevyTriplet) (f F G : ℝ → ℝ) (α β γ y : ℝ) (hf : ∀ w, f w = α * F w + β * G w + γ)
    (hF : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ F z) (hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G z)
    (hF2 : DifferentiableAt ℝ (deriv F) y) (hG2 : DifferentiableAt ℝ (deriv G) y)
    (hIF : Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0)) T.ν)
    (hIG : Integrable (fun z => G (y + z) - G y - (if |z| < 1 then deriv G y * z else 0)) T.ν) :
    Integrable (fun z => f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) T.ν ∧
      generator T f y = α * generator T F y + β * generator T G y := by
  obtain rfl : f = fun w => α * F w + β * G w + γ := funext hf
  exact gen_lin T F G α β γ y hF hG hF2 hG2 hIF hIG

/-- basic calculus facts for `Zq`, `Zbar` -/
lemma zfacts {W : ℝ → ℝ} (q : ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x) (hdc : ContinuousOn (deriv W) (Ioi 0)) :
    (∀ y, 0 < y → HasDerivAt (Zq q W) (q * W y) y) ∧
    (∀ y, HasDerivAt (Zbar q W) (Zq q W y) y) ∧
    (∀ y, 0 < y → DifferentiableAt ℝ (deriv (Zq q W)) y) ∧
    (∀ y, DifferentiableAt ℝ (deriv (Zbar q W)) y ↔ DifferentiableAt ℝ (Zq q W) y) ∧
    ContDiffOn ℝ 2 (Zq q W) (Ioi 0) ∧ ContDiffOn ℝ 2 (Zbar q W) (Ioi 0) := by
  have h1 : ∀ y, 0 < y → HasDerivAt (Zq q W) (q * W y) y := fun y hy => Zq_hasDerivAt q W hcont y hy
  have h2 : ∀ y, HasDerivAt (Zbar q W) (Zq q W y) y := fun y => Zbar_hasDerivAt' q W hcont hneg y
  have hdZ : ∀ y, 0 < y → deriv (Zq q W) =ᶠ[𝓝 y] fun z => q * W z := by
    intro y hy
    filter_upwards [Ioi_mem_nhds hy] with z hz using (h1 z hz).deriv
  have hdZb : deriv (Zbar q W) = Zq q W := funext fun y => (h2 y).deriv
  have h3 : ∀ y, 0 < y → DifferentiableAt ℝ (deriv (Zq q W)) y := by
    intro y hy
    exact ((hdiff y hy).const_mul q).congr_of_eventuallyEq (hdZ y hy)
  have hW1 : ContDiffOn ℝ 1 W (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hdiff x hx).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]; exact hdc
  have hZ2 : ContDiffOn ℝ 2 (Zq q W) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hW1.const_smul q).congr (fun x hx => by rw [(h1 x hx).deriv]; rfl)
  have hZ1 : ContDiffOn ℝ 1 (Zq q W) (Ioi 0) := hZ2.of_le (by norm_num)
  refine ⟨h1, h2, h3, fun y => by rw [hdZb], hZ2, ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x _ => (h2 x).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [hdZb]; exact hZ1

end AvramDividend.BailOut.T1.ScAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem scale_fL (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) (a : ℝ) (ha : 0 < a) :
    (∀ y : ℝ, y ≤ 0 → fL q W a y = fL q W a 0 + 0 * y) ∧ Continuous (fL q W a) ∧
      ContDiffOn ℝ 2 (fL q W a) (Ioi 0) ∧
      Tendsto (deriv (fL q W a)) (𝓝[>] 0) (𝓝 (W 0 / W a)) ∧
      deriv (fL q W a) a = 1 ∧
      (∀ y : ℝ, 0 < y →
        Integrable (fun z => fL q W a (y + z) - fL q W a y -
          (if |z| < 1 then deriv (fL q W a) y * z else 0)) Lv.triplet.ν ∧
        generator Lv.triplet (fL q W a) y - q * fL q W a y = 0) := by
  open AvramDividend.BailOut.T1.ScAux AvramDividend.BailOut.VPAux AvramDividend.BailOut.SCalc in
  obtain ⟨hpos, -, hdiff, hdc, -⟩ := scale_basic_facts Lv hL hq hW
  have hneg := hW.1
  have hcont := hW.2.2.1
  obtain ⟨h1, h2, h3, h4, hZ2, hZb2⟩ := zfacts q hcont hneg hdiff hdc
  have hWa : 0 < W a := hpos a ha
  have hqW : q * W a ≠ 0 := (mul_pos hq hWa).ne'
  have hZ0 : Zq q W 0 = 1 := Zq_nonpos q W hneg 0 le_rfl
  have hWt : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
    (hcont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hZt : Tendsto (Zq q W) (𝓝[>] 0) (𝓝 (Zq q W 0)) :=
    ((Zq_continuous q W hcont hneg).tendsto 0).mono_left nhdsWithin_le_nhds
  have hf : ∀ w, fL q W a w = (1 / (q * W a)) * Zq q W w + 0 * Zq q W w + 0 := by
    intro w; simp only [fL]; ring
  have hder : ∀ y, 0 < y → HasDerivAt (fL q W a) (W y / W a) y := by
    intro y hy
    have := (h1 y hy).div_const (q * W a)
    have he : q * W y / (q * W a) = W y / W a := by field_simp
    rw [he] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · simp only [fL, Zq_nonpos q W hneg y hy, hZ0]; ring
  · exact (Zq_continuous q W hcont hneg).div_const _
  · exact hZ2.div_const _
  · have ht : Tendsto (fun y => W y / W a) (𝓝[>] 0) (𝓝 (W 0 / W a)) := hWt.div_const _
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using ((hder y hy).deriv).symm
  · rw [(hder a ha).deriv]; exact div_self hWa.ne'
  · have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (Zq q W) z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (h1 z hz).differentiableAt
    obtain ⟨hI, hG⟩ := VP_Zq_harmonic Lv hL hq hW y hy
    obtain ⟨hI', hgen⟩ := gen_lin' Lv.triplet (fL q W a) (Zq q W) (Zq q W) _ _ _ y hf hev hev
      (h3 y hy) (h3 y hy) hI hI
    refine ⟨hI', ?_⟩
    rw [hgen, hf]
    linear_combination (1 / (q * W a)) * hG

theorem scale_fR (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) (a : ℝ) (ha : 0 < a) :
    (∀ y : ℝ, y ≤ 0 →
        fR q Lv.psiDerivZero W a y = fR q Lv.psiDerivZero W a 0 + (-1) * y) ∧
      Continuous (fR q Lv.psiDerivZero W a) ∧
      ContDiffOn ℝ 2 (fR q Lv.psiDerivZero W a) (Ioi 0) ∧
      Tendsto (deriv (fR q Lv.psiDerivZero W a)) (𝓝[>] 0)
        (𝓝 (-1 + Zq q W a * W 0 / W a)) ∧
      deriv (fR q Lv.psiDerivZero W a) a = 0 ∧
      (∀ y : ℝ, 0 < y →
        Integrable (fun z => fR q Lv.psiDerivZero W a (y + z) - fR q Lv.psiDerivZero W a y -
          (if |z| < 1 then deriv (fR q Lv.psiDerivZero W a) y * z else 0)) Lv.triplet.ν ∧
        generator Lv.triplet (fR q Lv.psiDerivZero W a) y -
          q * fR q Lv.psiDerivZero W a y = 0) := by
  open AvramDividend.BailOut.T1.ScAux AvramDividend.BailOut.VPAux AvramDividend.BailOut.SCalc in
  obtain ⟨hpos, -, hdiff, hdc, -⟩ := scale_basic_facts Lv hL hq hW
  have hneg := hW.1
  have hcont := hW.2.2.1
  obtain ⟨h1, h2, h3, h4, hZ2, hZb2⟩ := zfacts q hcont hneg hdiff hdc
  have hWa : 0 < W a := hpos a ha
  have hqW : q * W a ≠ 0 := (mul_pos hq hWa).ne'
  have hZ0 : Zq q W 0 = 1 := Zq_nonpos q W hneg 0 le_rfl
  have hWt : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
    (hcont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hZt : Tendsto (Zq q W) (𝓝[>] 0) (𝓝 (Zq q W 0)) :=
    ((Zq_continuous q W hcont hneg).tendsto 0).mono_left nhdsWithin_le_nhds
  have hf : ∀ w, fR q Lv.psiDerivZero W a w =
      (Zq q W a / (q * W a)) * Zq q W w + (-1) * Zbar q W w + (-(Lv.psiDerivZero / q)) := by
    intro w; simp only [fR]; ring
  have hder : ∀ y, 0 < y → HasDerivAt (fR q Lv.psiDerivZero W a)
      (-Zq q W y + Zq q W a * W y / W a) y := by
    intro y hy
    have := (((h2 y).neg).sub_const (Lv.psiDerivZero / q)).add ((h1 y hy).const_mul (Zq q W a / (q * W a)))
    have he : -Zq q W y + Zq q W a / (q * W a) * (q * W y) = -Zq q W y + Zq q W a * W y / W a := by
      field_simp
    rw [he] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp only [fR, Pi.add_apply, Pi.neg_apply])
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · simp only [fR, Zq_nonpos q W hneg y hy, hZ0, Zbar_nonpos q W hneg y hy, Zbar_nonpos q W hneg 0 le_rfl]
    ring
  · exact (((Zbar_continuous q W hcont hneg).neg).sub continuous_const).add
      (continuous_const.mul (Zq_continuous q W hcont hneg))
  · exact ((hZb2.neg).sub contDiffOn_const).add (contDiffOn_const.mul hZ2)
  · have ht : Tendsto (fun y => -Zq q W y + Zq q W a * W y / W a) (𝓝[>] 0)
        (𝓝 (-Zq q W 0 + Zq q W a * W 0 / W a)) :=
      hZt.neg.add ((hWt.const_mul _).div_const _)
    rw [hZ0] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using ((hder y hy).deriv).symm
  · rw [(hder a ha).deriv]; field_simp; ring
  · have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (Zq q W) z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (h1 z hz).differentiableAt
    have hevb : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (Zbar q W) z :=
      Eventually.of_forall fun z => (h2 z).differentiableAt
    obtain ⟨hI, hG⟩ := VP_Zq_harmonic Lv hL hq hW y hy
    obtain ⟨hIb, hGb⟩ := VP_Zbar_harmonic Lv hL hq hW y hy
    obtain ⟨hI', hgen⟩ := gen_lin' Lv.triplet (fR q Lv.psiDerivZero W a) (Zq q W) (Zbar q W) _ _ _ y hf
      hev hevb (h3 y hy) ((h4 y).2 (h1 y hy).differentiableAt) hI hIb
    refine ⟨hI', ?_⟩
    rw [hgen, hf]
    linear_combination (Zq q W a / (q * W a)) * hG - hGb

theorem scale_W0_ubv (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hnbv : ¬ Lv.triplet.BoundedVariation) : W 0 = 0 := by
  obtain ⟨L, -, -, -, -, -, hBViff, -, -, -, -, -, hSc⟩ := classical_bridge Lv
  exact AvramDividend.Classical.chat04_scale_zero_origin_of_unbounded_variation L
    (fun h => hnbv (hBViff.mp h)) q hq W (hSc q W hq.le hW)

end AvramDividend.BailOut.T1



/-!
# T1 module Top: assembly of Theorem 1

Fix `x ∈ [0, a]` and a double-barrier policy. `db_integrable` gives `L_T, R_T ∈ L¹`.
Treat `(F, c_L, c_R, d₀) = (f_L, 1, 0, W(0)/W(a))` and `(f_R, 0, -1, -1 + Z(a)W(0)/W(a))`
(`scale_fL`, `scale_fR`) simultaneously.
1. For `ε_k = 1/(k+1)`: `test_function` gives `g_k = affExp c_R β_k c_k` and `r_k`;
   `step_two_sided` (with `C = a`, any `s₁`) gives the two one-step properties; `g_k` is `C¹`
   and Lipschitz on `(-∞, a+1]` (its derivative `c_R + ∑ k c_k e^{ky}` is bounded there).
   `grid_two_sided`: `|E[e^{-qT} g_k(V_T)] - g_k(x) - E Λ_T(g_k)| ≤ 2 ε_k T`.
2. `Λ_T(g_k) → targetFun q T c_L c_R L R` a.s.: `deriv g_k a → F'(a) = c_L`, and for the
   `dR`-integral dominated convergence on the finite measure `dR|_{[0,T]}`: at jump points
   (`ΔR_u > 0`) `ρ_{g_k}(ΔR_u) → c_R`; at non-jump points `|g_k'(0) - c_R| ≤ |d₀ - c_R| + 2ε_k`,
   which `→ 0` in unbounded variation (`scale_W0_ubv`: `d₀ = c_R`) while in bounded variation
   that set is `dR`-null (`bv_pure_jump`). Uniform domination
   `|Λ_T(g_k)| ≤ (|c_L| + 1) L_T + (|c_R| + |d₀ - c_R| + 3) R_T` (`L_{T+} = L_T` a.s.), so
   `E Λ_T(g_k) → E targetFun`; `g_k → F` uniformly on `[0, a]` and `V_T ∈ [0, a]` a.s.
   Hence `E[e^{-qT} F(V_T)] - F(x) = -c_L E D_L[0,T] + c_R E D_R[0,T]`.
3. `T = m → ∞`: `D_A[0,m] ↑ ∫_{[0,∞)} e^{-qt} dA` (monotone convergence; measurability as in
   `DBVAux.measurable_discountedIntegral`) and `|E e^{-qm} F(V_m)| ≤ e^{-qm} sup_{[0,a]} |F| → 0`.
   For `f_L`: `E D_L = f_L(x)`; for `f_R`: `E D_R = f_R(x)`; both finite. Convert to the
   `EReal`/`lintegral` form of the statement.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.TopAux

open AvramDividend.BailOut AvramDividend.BailOut.VF AvramDividend.BailOut.T1

lemma hasDerivAt_affExp (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ) (y : ℝ) :
    HasDerivAt (affExp α β c) (α + ∑ k : Fin (N + 1), c k * (((k : ℕ) : ℝ) * Real.exp ((k : ℕ) * y))) y := by
  unfold affExp expSum
  have h1 : HasDerivAt (fun y => α * y + β) α y := by
    simpa using ((hasDerivAt_id y).const_mul α).add_const β
  have h2 : HasDerivAt (fun y => ∑ k : Fin (N + 1), c k * Real.exp ((k : ℕ) * y))
      (∑ k : Fin (N + 1), c k * (((k : ℕ) : ℝ) * Real.exp ((k : ℕ) * y))) y := by
    apply HasDerivAt.fun_sum
    intro k _
    have h0 : HasDerivAt (fun y : ℝ => ((k : ℕ) : ℝ) * y) ((k : ℕ) : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul ((k : ℕ) : ℝ)
    have := h0.exp.const_mul (c k)
    exact this.congr_deriv (by ring)
  exact h1.add h2

lemma affExp_contDiff (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ) : ContDiff ℝ 1 (affExp α β c) := by
  unfold affExp expSum
  apply ContDiff.add
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · apply ContDiff.sum
    intro k _
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma affExp_lip (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ) (M : ℝ) :
    ∃ K : ℝ, ∀ u v : ℝ, u ≤ M → v ≤ M →
      |affExp α β c u - affExp α β c v| ≤ K * |u - v| := by
  refine ⟨|α| + ∑ k : Fin (N + 1), |c k| * (((k : ℕ) : ℝ) * Real.exp ((k : ℕ) * M)), ?_⟩
  intro u v hu hv
  have hb : ∀ y ∈ Set.Iic M, ‖deriv (affExp α β c) y‖ ≤
      |α| + ∑ k : Fin (N + 1), |c k| * (((k : ℕ) : ℝ) * Real.exp ((k : ℕ) * M)) := by
    intro y hy
    rw [(hasDerivAt_affExp α β c y).deriv, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ)), abs_of_pos (Real.exp_pos _)]
    have hy' : y ≤ M := hy
    gcongr
  have := (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hasDerivAt_affExp α β c y).differentiableAt) hb hv hu
  simpa [Real.norm_eq_abs] using this

lemma pathExt_mono (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  split_ifs with h1 h2 h2
  · exact le_rfl
  · rw [← hA0]; exact hA bot_le
  · linarith
  · exact hA (Real.toNNReal_le_toNNReal hst)

lemma jumpAt_nonneg (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) (u : ℝ) : 0 ≤ jumpAt A u := by
  unfold jumpAt
  have := (pathExt_mono A hA hA0).leftLim_le (le_refl u)
  linarith

lemma jumpAt_measurable (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) : Measurable (jumpAt A) := by
  have hm := pathExt_mono A hA hA0
  exact hm.measurable.sub hm.leftLim.measurable

lemma jumpRatio_measurable (g : ℝ → ℝ) (hg : Continuous g) : Measurable (jumpRatio g) := by
  unfold jumpRatio
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.sub (hg.measurable.comp measurable_neg)).div measurable_id

lemma discOn_Icc_le (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) : discOn q A (Icc 0 T) ≤ ENNReal.ofReal (rlim A T) := by
  rw [← (pathMeasure_basic hA hA0).2.1 T hT]
  unfold discOn
  calc ∫⁻ t in Icc 0 T, ENNReal.ofReal (Real.exp (-q * t)) ∂(pathMeasure A)
      ≤ ∫⁻ _ in Icc 0 T, 1 ∂(pathMeasure A) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        rw [ENNReal.ofReal_le_one]
        apply Real.exp_le_one_iff.mpr
        nlinarith [ht.1]
    _ = pathMeasure A (Icc 0 T) := by simp

lemma rlim_le_succ (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) (T : ℝ) (hT : 0 ≤ T) :
    rlim A T ≤ A (T + 1).toNNReal := by
  unfold rlim
  have := (pathExt_mono A hA hA0).rightLim_le (show T < T + 1 by linarith)
  have h2 : pathExt A (T + 1) = A (T + 1).toNNReal := by
    unfold pathExt; rw [if_neg (by linarith)]
  linarith

lemma discOn_toReal_le (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) : (discOn q A (Icc 0 T)).toReal ≤ A (T + 1).toNNReal := by
  have h0 := (rlim_basic hA hA0).2.1 T
  exact (ENNReal.toReal_le_of_le_ofReal h0 (discOn_Icc_le A hA hA0 hq T hT)).trans
    (rlim_le_succ A hA hA0 T hT)

lemma discOn_ne_top (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) : discOn q A (Icc 0 T) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (discOn_Icc_le A hA hA0 hq T hT)

lemma discOn_toReal_eq_integral (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ}
    (hq : 0 ≤ q) (T : ℝ) (hT : 0 ≤ T) :
    (discOn q A (Icc 0 T)).toReal = ∫ u in Icc 0 T, Real.exp (-q * u) ∂(pathMeasure A) := by
  unfold discOn
  rw [integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
  · exact (by fun_prop : Measurable fun u : ℝ => Real.exp (-q * u)).aestronglyMeasurable

section Dynkin

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma measurable_controlledRight (Lv : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (π : Policy Ω)
    (hπ : IsPolicy 𝓕 π) (T : ℝ) (hT : 0 ≤ T) :
    Measurable (fun ω => controlledRight Lv x π T ω) := by
  obtain ⟨hLm, -, hL0, -, -, -, hLa, hRa⟩ := hπ
  have h1 : Measurable (fun ω => Lv.X T.toNNReal ω) := (Lv.adapted _).mono (𝓕.le _) le_rfl
  have h2 : Measurable (fun ω => π.R T.toNNReal ω) := (hRa _).mono (𝓕.le _) le_rfl
  have h3 : Measurable (fun ω => rlim (fun s => π.L s ω) (T.toNNReal : ℝ)) :=
    (rlim_measurable π.L hLm hL0 hLa Lv.filtration_right_continuous T.toNNReal).mono
      (𝓕.le _) le_rfl
  rw [Real.coe_toNNReal _ hT] at h3
  have : (fun ω => controlledRight Lv x π T ω) =
      fun ω => x + Lv.X T.toNNReal ω - rlim (fun s => π.L s ω) T + π.R T.toNNReal ω := by
    funext ω; rfl
  rw [this]
  exact ((measurable_const.add h1).sub h3).add h2

lemma jr_bound {g : ℝ → ℝ} {cR d₀ ε : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε)
    (hjump : ∀ z : ℝ, 0 < z → |jumpRatio g z - cR| ≤ ε + (|d₀ - cR| + ε) * min 1 (ε / z))
    (hder0 : |deriv g 0 - cR| ≤ |d₀ - cR| + 2 * ε) (z : ℝ) (hz : 0 ≤ z) :
    |jumpRatio g z - cR| ≤ |d₀ - cR| + 2 := by
  rcases eq_or_lt_of_le hz with h | h
  · subst h
    have hj : jumpRatio g 0 = deriv g 0 := by simp [jumpRatio]
    rw [hj]; linarith
  · have := hjump z h
    have hm : min 1 (ε / z) ≤ 1 := min_le_left _ _
    have hm0 : 0 ≤ min 1 (ε / z) := le_min zero_le_one (by positivity)
    nlinarith [abs_nonneg (d₀ - cR)]

lemma inner_bound (q T : ℝ) (hq : 0 ≤ q) (hT : 0 ≤ T) (R : ℝ≥0 → ℝ) (hRm : Monotone R)
    (hR0 : R 0 = 0) (G : ℝ → ℝ) (Cb : ℝ) (hG : ∀ z, 0 ≤ z → |G z| ≤ Cb) :
    |∫ u in Icc 0 T, Real.exp (-q * u) * G (jumpAt R u) ∂(pathMeasure R)| ≤
      Cb * R (T + 1).toNNReal := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hG 0 le_rfl)
  have hμ := (pathMeasure_basic hRm hR0).2.1 T hT
  have hfin : pathMeasure R (Icc 0 T) < ⊤ := by rw [hμ]; exact ENNReal.ofReal_lt_top
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := Cb) hfin
    (f := fun u => Real.exp (-q * u) * G (jumpAt R u)) (fun u hu => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-q * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      calc Real.exp (-q * u) * |G (jumpAt R u)| ≤ 1 * Cb :=
            mul_le_mul he (hG _ (jumpAt_nonneg R hRm hR0 u)) (abs_nonneg _) zero_le_one
        _ = Cb := one_mul _)
  rw [Real.norm_eq_abs] at h
  have hreal : (pathMeasure R).real (Icc 0 T) = rlim R T := by
    rw [measureReal_def, hμ, ENNReal.toReal_ofReal ((rlim_basic hRm hR0).2.1 T)]
  rw [hreal] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rlim_le_succ R hRm hR0 T hT) hCb)

lemma inner_limit (q T : ℝ) (hq : 0 ≤ q) (hT : 0 ≤ T) (R : ℝ≥0 → ℝ) (hRm : Monotone R)
    (hR0 : R 0 = 0) (cR d₀ : ℝ) (g : ℕ → ℝ → ℝ) (hgc : ∀ k, Continuous (g k)) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1) (hεlim : Tendsto ε atTop (𝓝 0))
    (hjump : ∀ k, ∀ z : ℝ, 0 < z →
      |jumpRatio (g k) z - cR| ≤ ε k + (|d₀ - cR| + ε k) * min 1 (ε k / z))
    (hder0 : ∀ k, |deriv (g k) 0 - cR| ≤ |d₀ - cR| + 2 * ε k)
    (hgood : ∀ᵐ u ∂(pathMeasure R), jumpAt R u = 0 → d₀ = cR) :
    Tendsto (fun k => ∫ u in Icc 0 T, Real.exp (-q * u) * jumpRatio (g k) (jumpAt R u)
      ∂(pathMeasure R)) atTop (𝓝 (cR * (discOn q R (Icc 0 T)).toReal)) := by
  haveI := (pathMeasure_basic hRm hR0).2.2.2.2
  have hfin : pathMeasure R (Icc 0 T) < ⊤ := measure_Icc_lt_top
  haveI : IsFiniteMeasure ((pathMeasure R).restrict (Icc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [discOn_toReal_eq_integral R hRm hR0 hq T hT, mul_comm, ← integral_mul_const]
  apply tendsto_integral_of_dominated_convergence (fun _ => |cR| + |d₀ - cR| + 2)
  · intro k
    exact ((by fun_prop : Measurable fun u : ℝ => Real.exp (-q * u)).mul
      ((jumpRatio_measurable _ (hgc k)).comp (jumpAt_measurable R hRm hR0))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hb := jr_bound (hε1 k) (hε k) (hjump k) (hder0 k) _ (jumpAt_nonneg R hRm hR0 u)
    have he : Real.exp (-q * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : |jumpRatio (g k) (jumpAt R u)| ≤ |cR| + |d₀ - cR| + 2 := by
      have := abs_sub_abs_le_abs_sub (jumpRatio (g k) (jumpAt R u)) cR; linarith
    calc Real.exp (-q * u) * |jumpRatio (g k) (jumpAt R u)| ≤ 1 * (|cR| + |d₀ - cR| + 2) :=
          mul_le_mul he h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · filter_upwards [ae_restrict_of_ae hgood] with u hu
    apply Tendsto.const_mul
    have hz := jumpAt_nonneg R hRm hR0 u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rcases eq_or_lt_of_le hz with h | h
    · have hd : d₀ = cR := hu h.symm
      have h2 : Tendsto (fun k => 2 * ε k) atTop (𝓝 0) := by simpa using hεlim.const_mul 2
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
      have hjr : jumpRatio (g k) (jumpAt R u) = deriv (g k) 0 := by
        rw [← h]; simp [jumpRatio]
      rw [Real.norm_eq_abs, hjr]
      have := hder0 k
      rw [hd, sub_self, abs_zero, zero_add] at this
      exact this
    · set z := jumpAt R u
      have h2 : Tendsto (fun k => ε k + (|d₀ - cR| + 1) * (ε k / z)) atTop (𝓝 0) := by
        have := hεlim.add ((hεlim.div_const z).const_mul (|d₀ - cR| + 1))
        simpa using this
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
      rw [Real.norm_eq_abs]
      refine (hjump k z h).trans (add_le_add le_rfl ?_)
      exact mul_le_mul (by linarith [hε1 k]) (min_le_right _ _)
        (le_min zero_le_one (div_nonneg (hε k).le h.le)) (by positivity)

lemma dynkin_T (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) {q : ℝ}
    (hq : 0 < q) (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) (π : Policy Ω)
    (hπ : IsDoubleBarrier Lv a x π)
    (F : ℝ → ℝ) (cL cR d₀ : ℝ)
    (hlin : ∀ y : ℝ, y ≤ 0 → F y = F 0 + cR * y) (hcont : Continuous F)
    (hC2 : ContDiffOn ℝ 2 F (Ioi 0)) (hd₀ : Tendsto (deriv F) (𝓝[>] 0) (𝓝 d₀))
    (hda : deriv F a = cL)
    (hgen : ∀ y : ℝ, 0 < y →
      Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν ∧
      generator Lv.triplet F y - q * F y = 0)
    (hubv : ¬ Lv.triplet.BoundedVariation → d₀ = cR)
    (T : ℝ) (hT : 0 < T) :
    Integrable (fun ω => targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω)) P ∧
    ∫ ω, targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω) ∂P =
      ∫ ω, Real.exp (-q * T) * F (controlledRight Lv x π T ω) ∂P - F x := by
  obtain ⟨hLm, hRm, hL0, hR0, -, -, -, -⟩ := hπ.1
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hεpos : ∀ k, 0 < ε k := fun k => by simp only [hεdef]; positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [hεdef]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htf := fun k => test_function Lv hL hq ha F cR d₀ hlin hcont hC2 hd₀ hgen (ε k) (hεpos k)
  choose β r N c hr hgenk hclose hderiv hjump hder0 using htf
  set g : ℕ → ℝ → ℝ := fun k => affExp cR (β k) (c k) with hgdef
  have hgc : ∀ k, Continuous (g k) := fun k => (affExp_contDiff cR (β k) (c k)).continuous
  have hfin := fun T' : ℝ≥0 => db_integrable Lv hL ha hx hπ T'
  set V : Ω → ℝ := fun ω => controlledRight Lv x π T ω with hV
  have hgrid : ∀ k, Integrable (fun ω => lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) (g k)) P ∧
      |∫ ω, Real.exp (-q * T) * g k (V ω) ∂P - g k x -
        ∫ ω, lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) (g k) ∂P| ≤ 2 * ε k * T := by
    intro k
    obtain ⟨hs1, hs2⟩ := step_two_sided Lv hL hq ha (hεpos k) (hr k) cR (β k) (c k) (hgenk k) 0
    obtain ⟨K, hK⟩ := affExp_lip cR (β k) (c k) (a + 1)
    exact grid_two_sided Lv hq ha hx hπ hfin (g k) (affExp_contDiff cR (β k) (c k)) K hK 0
      (hεpos k) hs1 hs2 T hT
  -- (ii) the terminal term
  have hVae : ∀ᵐ ω ∂P, V ω ∈ Icc 0 a := by
    filter_upwards [hπ.2] with ω hω using hω.2.1 T hT.le
  have hVm : Measurable V := measurable_controlledRight Lv x π hπ.1 T hT.le
  obtain ⟨M, hM⟩ : ∃ M, ∀ v ∈ Icc 0 a, |F v| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 a) hcont.continuousOn
    exact ⟨M, fun v hv => by simpa [Real.norm_eq_abs] using hM v hv⟩
  have hexp1 : Real.exp (-q * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hA : Tendsto (fun k => ∫ ω, Real.exp (-q * T) * g k (V ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-q * T) * F (V ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + 1)
    · intro k; exact (measurable_const.mul ((hgc k).measurable.comp hVm)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      filter_upwards [hVae] with ω hω
      have h1 := hclose k (V ω) hω
      have h2 := hM (V ω) hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h3 : |g k (V ω)| ≤ M + 1 := by
        have := abs_sub_abs_le_abs_sub (g k (V ω)) (F (V ω))
        have := hε1 k
        simp only [hgdef] at *
        linarith
      calc Real.exp (-q * T) * |g k (V ω)| ≤ 1 * (M + 1) :=
            mul_le_mul hexp1 h3 (abs_nonneg _) zero_le_one
        _ = M + 1 := one_mul _
    · filter_upwards [hVae] with ω hω
      apply Tendsto.const_mul
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hεlim
      rw [Real.norm_eq_abs]; exact hclose k (V ω) hω
  have hB2 : Tendsto (fun k => g k x) atTop (𝓝 (F x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hεlim
    rw [Real.norm_eq_abs]; exact hclose k x hx
  -- (iv) the grid remainder
  have hgood : ∀ᵐ ω ∂P, ∀ᵐ u ∂(pathMeasure (fun t => π.R t ω)),
      jumpAt (fun t => π.R t ω) u = 0 → d₀ = cR := by
    by_cases hBV : Lv.triplet.BoundedVariation
    · filter_upwards [bv_pure_jump Lv hL hBV ha hx hπ] with ω hω
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) hω
      exact (_root_.not_imp.mp hu).1
    · exact Filter.Eventually.of_forall fun ω => Filter.Eventually.of_forall fun u _ => hubv hBV
  have hΛlim : ∀ᵐ ω ∂P, Tendsto
      (fun k => lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) (g k)) atTop
      (𝓝 (targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω))) := by
    filter_upwards [hgood] with ω hω
    unfold lamFun targetFun
    apply Tendsto.add
    · apply Tendsto.mul_const
      apply Tendsto.neg
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hεlim
      rw [Real.norm_eq_abs, ← hda]; exact hderiv k
    · exact inner_limit q T hq.le hT.le _ (hRm ω) (hR0 ω) cR d₀ g hgc ε hεpos hε1 hεlim hjump
        hder0 hω
  set Cb : ℝ := |cR| + |d₀ - cR| + 2 with hCb
  set B : Ω → ℝ := fun ω => (|cL| + 1) * π.L (T + 1).toNNReal ω + Cb * π.R (T + 1).toNNReal ω
    with hBdef
  have hbound : ∀ k, ∀ ω,
      |lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) (g k)| ≤ B ω := by
    intro k ω
    unfold lamFun
    have hDL := discOn_toReal_le _ (hLm ω) (hL0 ω) hq.le T hT.le
    have hDL0 : 0 ≤ (discOn q (fun t => π.L t ω) (Icc 0 T)).toReal := ENNReal.toReal_nonneg
    have hda' : |deriv (g k) a| ≤ |cL| + 1 := by
      have h1 := hderiv k
      rw [hda] at h1
      have := abs_sub_abs_le_abs_sub (deriv (g k) a) cL
      have := hε1 k
      linarith
    have hI := inner_bound q T hq.le hT.le _ (hRm ω) (hR0 ω) (jumpRatio (g k)) Cb (fun z hz => by
      have := jr_bound (hε1 k) (hεpos k) (hjump k) (hder0 k) z hz
      have := abs_sub_abs_le_abs_sub (jumpRatio (g k) z) cR
      simp only [hCb]; linarith)
    have hLnn : 0 ≤ π.L (T + 1).toNNReal ω := by rw [← hL0 ω]; exact hLm ω bot_le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hDL0]
    exact add_le_add (mul_le_mul hda' hDL hDL0 (by positivity)) hI
  have hBint : Integrable B P := ((hfin _).1.const_mul _).add ((hfin _).2.const_mul _)
  have hΛtend : Tendsto (fun k => ∫ ω, lamFun q a T (fun t => π.L t ω) (fun t => π.R t ω) (g k) ∂P)
      atTop (𝓝 (∫ ω, targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence B (fun k => (hgrid k).1.aestronglyMeasurable) hBint
      (fun k => Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbound k ω)
      hΛlim
  have htf_int : Integrable
      (fun ω => targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω)) P := by
    refine Integrable.mono' hBint (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hgrid k).1.aestronglyMeasurable) hΛlim) ?_
    filter_upwards [hΛlim] with ω hω
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hω.abs (Filter.Eventually.of_forall fun k => hbound k ω)
  refine ⟨htf_int, ?_⟩
  have hlim := (hA.sub hB2).sub hΛtend
  have herr : Tendsto (fun k => 2 * ε k * T) atTop (𝓝 0) := by
    simpa using (hεlim.const_mul 2).mul_const T
  have h0 : |∫ ω, Real.exp (-q * T) * F (V ω) ∂P - F x -
      ∫ ω, targetFun q T cL cR (fun t => π.L t ω) (fun t => π.R t ω) ∂P| ≤ 0 :=
    le_of_tendsto_of_tendsto hlim.abs herr (Filter.Eventually.of_forall fun k => (hgrid k).2)
  have := abs_nonpos_iff.mp h0
  linarith

end Dynkin

section Tail

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma discOn_iSup (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : A 0 = 0) (q : ℝ) :
    ⨆ m : ℕ, discOn q A (Icc 0 ((m : ℝ) + 1)) = discountedIntegral q A := by
  have hU : (⋃ m : ℕ, Icc (0 : ℝ) ((m : ℝ) + 1)) = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨m, h, -⟩; exact h
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact ⟨m, h, by linarith⟩
  have hdir : Directed (· ⊆ ·) (fun m : ℕ => Icc (0 : ℝ) ((m : ℝ) + 1)) := by
    apply Monotone.directed_le
    intro m n hmn
    exact Icc_subset_Icc le_rfl (by gcongr)
  unfold discOn discountedIntegral
  rw [← setLIntegral_iUnion_of_directed _ hdir, hU]
  have hae : ∀ᵐ t ∂(pathMeasure A), t ∈ Ici (0 : ℝ) := by
    rw [ae_iff]
    have hs : {t : ℝ | ¬ t ∈ Ici 0} = Iio 0 := by ext t; simp
    rw [hs]
    exact (pathMeasure_basic hA hA0).1
  rw [Measure.restrict_eq_self_of_ae_mem hae]

lemma tail_limit (A : ℝ≥0 → Ω → ℝ) (hAm : ∀ ω, Monotone fun t => A t ω)
    (hA0 : ∀ ω, A 0 ω = 0) {q : ℝ} (hq : 0 < q) (y : ℝ) (E : ℕ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hint : ∀ m : ℕ, Integrable
      (fun ω => -(discOn q (fun t => A t ω) (Icc 0 ((m : ℝ) + 1))).toReal) P)
    (heq : ∀ m : ℕ,
      ∫ ω, -(discOn q (fun t => A t ω) (Icc 0 ((m : ℝ) + 1))).toReal ∂P = E m - y) :
    ((∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P : ℝ≥0∞) : EReal) = (y : EReal) := by
  set D : ℕ → Ω → ℝ≥0∞ := fun m ω => discOn q (fun t => A t ω) (Icc 0 ((m : ℝ) + 1)) with hD
  have hDfin : ∀ m ω, D m ω ≠ ⊤ := fun m ω =>
    discOn_ne_top _ (hAm ω) (hA0 ω) hq.le _ (by positivity)
  have hint' : ∀ m, Integrable (fun ω => (D m ω).toReal) P := fun m => by
    simpa using (hint m).neg
  have heq' : ∀ m, ∫ ω, (D m ω).toReal ∂P = y - E m := fun m => by
    have := heq m
    rw [integral_neg] at this
    simp only [hD]
    linarith
  have hDofr : ∀ m, D m = fun ω => ENNReal.ofReal (D m ω).toReal := fun m =>
    funext fun ω => (ENNReal.ofReal_toReal (hDfin m ω)).symm
  have hDm : ∀ m, AEMeasurable (D m) P := fun m => by
    rw [hDofr m]; exact (hint' m).aemeasurable.ennreal_ofReal
  have hmono : ∀ ω, Monotone fun m => D m ω := fun ω m n hmn => by
    simp only [hD, discOn]
    exact lintegral_mono_set (Icc_subset_Icc le_rfl (by gcongr))
  have hsup : ∀ ω, ⨆ m, D m ω = discountedIntegral q (fun t => A t ω) := fun ω =>
    discOn_iSup _ (hAm ω) (hA0 ω) q
  have hlint : ∀ m, ∫⁻ ω, D m ω ∂P = ENNReal.ofReal (y - E m) := by
    intro m
    rw [← heq' m, ofReal_integral_eq_lintegral_ofReal (hint' m)
      (Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω => (ENNReal.ofReal_toReal (hDfin m ω)).symm
  have hmain : ∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P = ⨆ m, ENNReal.ofReal (y - E m) := by
    calc ∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P = ∫⁻ ω, ⨆ m, D m ω ∂P :=
          lintegral_congr fun ω => (hsup ω).symm
      _ = ⨆ m, ∫⁻ ω, D m ω ∂P := lintegral_iSup' hDm (Filter.Eventually.of_forall hmono)
      _ = _ := iSup_congr hlint
  have hmono2 : Monotone fun m => ENNReal.ofReal (y - E m) := by
    intro m n h
    simp only
    rw [← hlint, ← hlint]
    exact lintegral_mono fun ω => hmono ω h
  have h3 : Tendsto (fun m => y - E m) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub hE
  have h1 := tendsto_atTop_iSup hmono2
  have h2 : Tendsto (fun m => ENNReal.ofReal (y - E m)) atTop (𝓝 (ENNReal.ofReal y)) :=
    ENNReal.tendsto_ofReal h3
  have heqv := tendsto_nhds_unique h1 h2
  have hy : 0 ≤ y := by
    refine ge_of_tendsto h3 (Filter.Eventually.of_forall fun m => ?_)
    rw [← heq' m]
    exact integral_nonneg fun ω => ENNReal.toReal_nonneg
  rw [hmain, heqv, EReal.coe_ennreal_ofReal, max_eq_left hy]

lemma terminal_tendsto (Lv : SpectrallyNegativeLevy P 𝓕) (a x : ℝ) (π : Policy Ω)
    (hπ : IsDoubleBarrier Lv a x π) (F : ℝ → ℝ) (hcont : Continuous F) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun m : ℕ => ∫ ω, Real.exp (-q * ((m : ℝ) + 1)) *
      F (controlledRight Lv x π ((m : ℝ) + 1) ω) ∂P) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ v ∈ Icc 0 a, |F v| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 a) hcont.continuousOn
    exact ⟨M, fun v hv => by simpa [Real.norm_eq_abs] using hM v hv⟩
  have hlin : Tendsto (fun m : ℕ => q * ((m : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hq (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hexp : Tendsto (fun m : ℕ => Real.exp (-q * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    refine this.congr fun m => ?_
    simp only [Function.comp, neg_mul]
  have hb : Tendsto (fun m : ℕ => Real.exp (-q * ((m : ℝ) + 1)) * M) atTop (𝓝 0) := by
    simpa using hexp.mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hb
  rw [sub_zero]
  have hT : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => Real.exp (-q * ((m : ℝ) + 1)) * F (controlledRight Lv x π ((m : ℝ) + 1) ω))
    (C := Real.exp (-q * ((m : ℝ) + 1)) * M) (by
      filter_upwards [hπ.2] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hM _ (hω.2.1 _ hT)) (Real.exp_pos _).le)
  simpa using h

end Tail

end AvramDividend.BailOut.T1.TopAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

theorem theorem1_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (π : Policy Ω)
    (hπ : IsDoubleBarrier Lv a x π) :
    ((∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P : ℝ≥0∞) : EReal) =
        ((Zq q W x / (q * W a) : ℝ) : EReal) ∧
      ((∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P : ℝ≥0∞) : EReal) =
        ((-Zbar q W x - Lv.psiDerivZero / q + Zq q W a / (q * W a) * Zq q W x : ℝ) : EReal) := by
  obtain ⟨hLm, hRm, hL0, hR0, -, -, -, -⟩ := hπ.1
  have hTpos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  refine ⟨?_, ?_⟩
  · obtain ⟨hlin, hcont, hC2, hd0, hda, hgen⟩ := scale_fL Lv hL hq hW a ha
    have hubv : ¬ Lv.triplet.BoundedVariation → W 0 / W a = 0 := fun h => by
      rw [scale_W0_ubv Lv hL hq hW h, zero_div]
    have hTL : ∀ T : ℝ, (fun ω => targetFun q T 1 0 (fun t => π.L t ω) (fun t => π.R t ω)) =
        fun ω => -(discOn q (fun t => π.L t ω) (Icc 0 T)).toReal := fun T =>
      funext fun ω => by simp only [targetFun]; ring
    have hfinal := TopAux.tail_limit (P := P) π.L hLm hL0 hq (fL q W a x)
      (fun m : ℕ => ∫ ω, Real.exp (-q * ((m : ℝ) + 1)) *
        fL q W a (controlledRight Lv x π ((m : ℝ) + 1) ω) ∂P)
      (TopAux.terminal_tendsto Lv a x π hπ _ hcont hq)
      (fun m => by
        have h := (TopAux.dynkin_T Lv hL hq a x ha hx π hπ (fL q W a) 1 0 (W 0 / W a) hlin hcont
          hC2 hd0 hda hgen hubv ((m : ℝ) + 1) (hTpos m)).1
        rw [hTL] at h; exact h)
      (fun m => by
        have h := (TopAux.dynkin_T Lv hL hq a x ha hx π hπ (fL q W a) 1 0 (W 0 / W a) hlin hcont
          hC2 hd0 hda hgen hubv ((m : ℝ) + 1) (hTpos m)).2
        rw [hTL] at h; exact h)
    rw [hfinal]; rfl
  · obtain ⟨hlin, hcont, hC2, hd0, hda, hgen⟩ := scale_fR Lv hL hq hW a ha
    have hubv : ¬ Lv.triplet.BoundedVariation → -1 + Zq q W a * W 0 / W a = -1 := fun h => by
      rw [scale_W0_ubv Lv hL hq hW h]; simp
    have hTR : ∀ T : ℝ, (fun ω => targetFun q T 0 (-1) (fun t => π.L t ω) (fun t => π.R t ω)) =
        fun ω => -(discOn q (fun t => π.R t ω) (Icc 0 T)).toReal := fun T =>
      funext fun ω => by simp only [targetFun]; ring
    have hfinal := TopAux.tail_limit (P := P) π.R hRm hR0 hq (fR q Lv.psiDerivZero W a x)
      (fun m : ℕ => ∫ ω, Real.exp (-q * ((m : ℝ) + 1)) *
        fR q Lv.psiDerivZero W a (controlledRight Lv x π ((m : ℝ) + 1) ω) ∂P)
      (TopAux.terminal_tendsto Lv a x π hπ _ hcont hq)
      (fun m => by
        have h := (TopAux.dynkin_T Lv hL hq a x ha hx π hπ (fR q Lv.psiDerivZero W a) 0 (-1)
          (-1 + Zq q W a * W 0 / W a) hlin hcont hC2 hd0 hda hgen hubv ((m : ℝ) + 1) (hTpos m)).1
        rw [hTR] at h; exact h)
      (fun m => by
        have h := (TopAux.dynkin_T Lv hL hq a x ha hx π hπ (fR q Lv.psiDerivZero W a) 0 (-1)
          (-1 + Zq q W a * W 0 / W a) hlin hcont hC2 hd0 hda hgen hubv ((m : ℝ) + 1) (hTpos m)).2
        rw [hTR] at h; exact h)
    rw [hfinal]; rfl

end AvramDividend.BailOut.T1



theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (π : AvramDividend.BailOut.Policy Ω)
    (hπ : AvramDividend.BailOut.IsDoubleBarrier Lv a x π) :
    ((∫⁻ ω, AvramDividend.BailOut.discountedIntegral q (fun t => π.L t ω) ∂P : ENNReal) : EReal) =
        ((AvramDividend.BailOut.Zq q W x / (q * W a) : ℝ) : EReal) ∧
      ((∫⁻ ω, AvramDividend.BailOut.discountedIntegral q (fun t => π.R t ω) ∂P : ENNReal) : EReal) =
        ((-AvramDividend.BailOut.Zbar q W x - Lv.psiDerivZero / q +
          AvramDividend.BailOut.Zq q W a / (q * W a) * AvramDividend.BailOut.Zq q W x : ℝ) : EReal) :=
  AvramDividend.BailOut.T1.theorem1_core Lv hL hq hW a x ha hx π hπ

