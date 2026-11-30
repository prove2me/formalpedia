-- Prove2me | solution 1 for AvramDividend.BailOut.double_barrier_value_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:20.802997+00:00
-- url     : https://prove2.me/submissions/ee9d7821-08bc-4eb5-98e3-61d77454f795

import Mathlib
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_e8.hex_2a.Thm_AvramDividend_Classical_avram_ja18g_original_levy_X_time_mean_triplet
import Theorems.hex_79.hex_a6.Thm_AvramDividend_Classical_avram_redux11_original_BV_raw_removed_residual_zero_ae
import Theorems.hex_bd.hex_b2.Thm_AvramDividend_Classical_bv_drift_deficit_ae_monotone_all_times
import Theorems.hex_1f.hex_12.Thm_AvramDividend_Classical_bv_scale_origin_drift_product_one
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction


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



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBZAux

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- the good set of paths: monotone drift deficit and pure-jump decomposition -/
def good (Lv : SpectrallyNegativeLevy P 𝓕) : Set Ω :=
  {ω | Monotone (Sp Lv.triplet.drift (fun s => Lv.X s ω)) ∧
    PJ Lv.triplet.drift (fun s => Lv.X s ω)}

lemma ldet_leftcont (x d : ℝ) (t : ℝ≥0) : ContinuousWithinAt (Ldet x d) (Iic t) t := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h | h
  · subst h
    have : Iic (0 : ℝ≥0) ⊆ {0} := by intro u hu; simpa using hu
    exact (continuousWithinAt_singleton).mono this
  · apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun s : ℝ≥0 => x + d * (s : ℝ)) t :=
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).continuousAt
    apply hc.congr
    filter_upwards [Ioi_mem_nhds h] with s hs
    have : s ≠ 0 := ne_of_gt hs
    simp [Ldet, this]

lemma setup [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤) :
    ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕,
      L.Standing ∧ L.BoundedVariation ∧ L.drift = Lv.triplet.drift ∧
      L.ν = Lv.triplet.ν ∧ (∀ᵐ ω ∂P, ∀ t, L.X t ω = Lv.X t ω) ∧
      ∫ ω, L.X 1 ω ∂P = Lv.psiDerivZero ∧
      (∀ (q : ℝ) (W : ℝ → ℝ), 0 ≤ q → Lv.triplet.IsScaleFunction q W →
        AvramDividend.Classical.IsScaleFunction L q W) ∧
      0 < Lv.triplet.drift ∧ (∀ᵐ ω ∂P, ω ∈ good Lv) := by
  obtain ⟨L, -, -, hνeq, hX, -, hBV, hdr, hSt, hmean, -, -, hScale⟩ := classical_bridge Lv
  have hLvBV : Lv.triplet.BoundedVariation := by
    refine ⟨hσ, lt_of_le_of_lt ?_ hν⟩
    calc ∫⁻ y in Ioo (-1 : ℝ) 0, ‖y‖ₑ ∂Lv.triplet.ν
        ≤ ∫⁻ y in Ioo (-1 : ℝ) 0, (1 : ℝ≥0∞) ∂Lv.triplet.ν := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro y hy
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_one.mpr
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hy.1, hy.2]
      _ = Lv.triplet.ν (Ioo (-1 : ℝ) 0) := by simp
      _ ≤ Lv.triplet.ν (Iio 0) := measure_mono Ioo_subset_Iio_self
  have hdpos : 0 < Lv.triplet.drift := by
    by_contra h
    push Not at h
    exact hL.1 (Or.inr ⟨hLvBV, h⟩)
  have hLSt := hSt hL
  have hLBV := hBV.mpr hLvBV
  refine ⟨L, hLSt, hLBV, hdr, hνeq, hX, hmean, hScale, hdpos, ?_⟩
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

theorem exists_zero_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ π : Policy Ω, IsDoubleBarrier Lv 0 x π := by
  classical
  obtain ⟨L, -, -, -, -, -, -, -, hdpos, hgood⟩ := setup Lv hL hσ hν
  set d := Lv.triplet.drift with hd
  set G := good Lv with hG
  have hGc : P Gᶜ = 0 := by
    rw [ae_iff] at hgood
    simpa [compl_def] using hgood
  have hGm : ∀ t, MeasurableSet[𝓕 t] G := fun t =>
    (𝓕.mono bot_le _ (Lv.filtration_complete _ hGc)).of_compl
  refine ⟨⟨fun t _ => Ldet x d t, fun t ω => if ω ∈ G then Sp d (fun s => Lv.X s ω) t else 0⟩,
    ?_, ?_⟩
  · refine ⟨fun ω => Ldet_monotone hx hdpos.le, fun ω => ?_, fun ω => Ldet_zero x d,
      fun ω => ?_, fun ω t => ldet_leftcont x d t, fun ω t => ?_, fun t => ?_, fun t => ?_⟩
    · by_cases hω : ω ∈ G
      · simp only [hω, if_true]; exact hω.1
      · simp only [hω, if_false]; exact monotone_const
    · show (if ω ∈ G then Sp d (fun s => Lv.X s ω) 0 else 0) = 0
      split_ifs
      · exact Sp_zero (Lv.X_zero ω)
      · rfl
    · by_cases hω : ω ∈ G
      · simp only [hω, if_true]; exact Sp_rc (Lv.right_continuous ω) t
      · simp only [hω, if_false]; exact continuousWithinAt_const
    · exact measurable_const
    · show Measurable[𝓕 t] (fun ω => if ω ∈ G then Sp d (fun s => Lv.X s ω) t else 0)
      apply Measurable.ite (hGm t) _ measurable_const
      simp only [Sp]
      exact measurable_const.sub (Lv.adapted t)
  · filter_upwards [hgood] with ω hω
    simp only [hω, if_true]
    have hcR : ∀ t : ℝ, 0 ≤ t → controlledRight Lv x
        ⟨fun t _ => Ldet x d t, fun t ω => if ω ∈ G then Sp d (fun s => Lv.X s ω) t else 0⟩
        t ω = 0 := by
      intro t ht
      simp only [controlledRight, hω, if_true]
      rw [rightLim_pathExt_Ldet x d ht]
      simp only [Sp, Real.coe_toNNReal _ ht]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have h0 : t ≠ 0 := ne_of_gt ht
      have : controlled Lv x
          ⟨fun t _ => Ldet x d t, fun t ω => if ω ∈ G then Sp d (fun s => Lv.X s ω) t else 0⟩
          t ω = 0 := by
        simp only [controlled, hω, if_true, Ldet, h0, if_false, Sp]; ring
      rw [this]; exact ⟨le_rfl, le_rfl⟩
    · intro t ht; rw [hcR t ht]; exact ⟨le_rfl, le_rfl⟩
    · apply measure_mono_null _ (pathMeasure_Iio_zero _)
      intro t ht
      simp only [mem_compl_iff, mem_setOf_eq, not_and] at ht
      by_contra h
      exact ht (not_lt.mp h) (hcR t (not_lt.mp h))
    · apply measure_mono_null _ (pathMeasure_Iio_zero _)
      intro t ht
      simp only [mem_compl_iff, mem_setOf_eq, not_and] at ht
      by_contra h
      exact ht (not_lt.mp h) (hcR t (not_lt.mp h))
    · exact pathMeasure_Ldet_ms_Sp hx hdpos.le (Lv.X_zero ω) (Lv.right_continuous ω) hω.1 hω.2

theorem value_zero_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {φ : ℝ}
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤)
    (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω) (hπ : IsDoubleBarrier Lv 0 x π) :
    IsAdmissible Lv q x π ∧ policyValue P q φ π = ((vbar Lv q φ W 0 x : ℝ) : EReal) := by
  obtain ⟨L, hLSt, hLBV, hdr, hνeq, hX, hmean, hScale, hdpos, hgood⟩ := setup Lv hL hσ hν
  set d := Lv.triplet.drift with hd
  have hpol0 := hπ.1
  obtain ⟨hpol, hdb⟩ := hπ
  obtain ⟨hLm, hRm, hL0, hR0, -, hRrc, -, -⟩ := hpol
  have hid : ∀ᵐ ω ∂P, pathMeasure (fun t => π.L t ω) = pathMeasure (Ldet x d) ∧
      pathMeasure (fun t => π.R t ω) = pathMeasure (Sp d (fun s => Lv.X s ω)) := by
    filter_upwards [hgood, hdb] with ω hω h
    obtain ⟨-, h2, -, -, h5⟩ := h
    refine pathwise_identify hx hdpos.le (Lv.X_zero ω) (Lv.right_continuous ω) hω.1 hω.2
      (hLm ω) (hL0 ω) (hRm ω) (hR0 ω) (hRrc ω) ?_ h5
    intro t ht
    have := h2 t ht
    exact le_antisymm this.2 this.1
  -- dividends
  have hDL : ∀ᵐ ω ∂P, discountedIntegral q (fun t => π.L t ω) = ENNReal.ofReal (x + d / q) := by
    filter_upwards [hid] with ω h
    have e : discountedIntegral q (fun t => π.L t ω) = discountedIntegral q (Ldet x d) := by
      unfold discountedIntegral; rw [h.1]
    rw [e, discountedIntegral_eq (Ldet_monotone hx hdpos.le) (Ldet_zero x d) hq]
    have := lintegral_Ioi_affine_exp hq x d 0 (by simpa using hx) hdpos.le
    simp only [mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul] at this
    rw [← this]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [rightLim_pathExt_Ldet x d (le_of_lt hs)]
  -- injections
  set f : Ω → ℝ → ℝ≥0∞ := fun ω s =>
    ENNReal.ofReal (q * Real.exp (-q * s) * (d * s - L.X s.toNNReal ω)) with hf
  have hjoint := AvramDividend.Classical.chat04_levy_joint_time_state_measurable L
  have hfm : Measurable (Function.uncurry f) := by
    apply ENNReal.measurable_ofReal.comp
    have h1 : Measurable (fun p : Ω × ℝ => L.X p.2.toNNReal p.1) :=
      hjoint.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
    have h2 : Measurable (fun p : Ω × ℝ => q * Real.exp (-q * p.2)) := by fun_prop
    have h3 : Measurable (fun p : Ω × ℝ => d * p.2) := by fun_prop
    exact h2.mul (h3.sub h1)
  have hDR : ∀ᵐ ω ∂P, discountedIntegral q (fun t => π.R t ω) = ∫⁻ s in Ioi 0, f ω s := by
    filter_upwards [hid, hgood, hX] with ω h hω hXω
    have e : discountedIntegral q (fun t => π.R t ω) =
        discountedIntegral q (Sp d (fun s => Lv.X s ω)) := by
      unfold discountedIntegral; rw [h.2]
    rw [e, discountedIntegral_eq hω.1 (Sp_zero (Lv.X_zero ω)) hq]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [rightLim_pathExt_Sp (Lv.X_zero ω) (Lv.right_continuous ω)]
    simp only [hf, Sp, Real.coe_toNNReal _ (le_of_lt hs), hXω, ← hd]
  have hInt := AvramDividend.Classical.avram_ja18_standing_X_integrable_fixedtime L hLSt
  have hνfin : L.ν (Iio (0 : ℝ)) ≠ ⊤ := by rw [hνeq]; exact hν.ne
  have hmeanT := AvramDividend.Classical.avram_ja18g_original_levy_X_time_mean_triplet L hLSt hνfin
  have hmeanS : ∀ s : ℝ≥0, ∫ ω, L.X s ω ∂P = (s : ℝ) * Lv.psiDerivZero := by
    intro s
    have h1 := hmeanT 1
    rw [hmean] at h1
    rw [hmeanT s, h1]; simp
  set m := d - Lv.psiDerivZero with hm
  have hnn : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂P, 0 ≤ d * s - L.X s.toNNReal ω := by
    intro s hs
    filter_upwards [hgood, hX] with ω hω hXω
    have h0 : Sp d (fun s => Lv.X s ω) 0 ≤ Sp d (fun s => Lv.X s ω) s.toNNReal := hω.1 bot_le
    have e0 : Sp d (fun s => Lv.X s ω) 0 = 0 := Sp_zero (Lv.X_zero ω)
    have e1 : Sp d (fun s => Lv.X s ω) s.toNNReal = d * s - Lv.X s.toNNReal ω := by
      simp only [Sp, Real.coe_toNNReal _ hs]
    rw [hXω]; linarith
  have hm0 : 0 ≤ m := by
    have h1 : ∫ ω, (d * 1 - L.X 1 ω) ∂P = m := by
      rw [integral_sub (integrable_const _) (hInt 1), integral_const, hmean]; simp [hm]
    rw [← h1]
    apply integral_nonneg_of_ae
    filter_upwards [hnn 1 zero_le_one] with ω hω
    rw [Real.toNNReal_one] at hω
    exact hω
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ ω, f ω s ∂P =
      ENNReal.ofReal (q * Real.exp (-q * s) * (0 + m * s)) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hi : Integrable (fun ω => q * Real.exp (-q * s) * (d * s - L.X s.toNNReal ω)) P :=
      ((integrable_const _).sub (hInt _)).const_mul _
    rw [hf]
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · congr 1
      rw [integral_const_mul, integral_sub (integrable_const _) (hInt _), integral_const,
        hmeanS, Real.coe_toNNReal _ hs0, probReal_univ, one_smul, hm]
      ring
    · filter_upwards [hnn s hs0] with ω hω
      exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) hω
  have hERint : ∫⁻ ω, (∫⁻ s in Ioi 0, f ω s) ∂P = ENNReal.ofReal (m / q) := by
    rw [lintegral_lintegral_swap hfm.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi hinner]
    have := lintegral_Ioi_affine_exp hq 0 m 0 (by simp) hm0
    simp only [mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul, zero_add] at this
    simpa using this
  have hRint : ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P = ENNReal.ofReal (m / q) := by
    rw [lintegral_congr_ae hDR]; exact hERint
  have hLint : ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P = ENNReal.ofReal (x + d / q) := by
    rw [lintegral_congr_ae hDL, lintegral_const, measure_univ, mul_one]
  refine ⟨⟨hpol0, ?_, ?_⟩, ?_⟩
  · filter_upwards [hdb] with ω h
    intro t ht
    exact (h.1 t ht).1
  · have hmeas : Measurable (fun ω => ∫⁻ s in Ioi 0, f ω s) := hfm.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
    have hfin := ae_lt_top hmeas (by rw [hERint]; exact ENNReal.ofReal_ne_top)
    filter_upwards [hfin, hDR] with ω h1 h2
    rw [h2]; exact h1
  · unfold policyValue
    rw [hLint, hRint, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity), max_eq_left (div_nonneg hm0 hq.le), ← EReal.coe_mul,
      ← EReal.coe_sub]
    congr 1
    have hW0 : d * W 0 = 1 := by
      have := AvramDividend.Classical.bv_scale_origin_drift_product_one L hLSt hLBV q hq W
        (hScale q W hq.le hW)
      rwa [hdr] at this
    have hZ0 : Zq q W 0 = 1 := by simp [Zq, Wbar]
    have hZb0 : Zbar q W 0 = 0 := by simp [Zbar]
    have hW0' : W 0 = 1 / d := by field_simp; linarith
    have hqne : q ≠ 0 := hq.ne'
    have hdne : d ≠ 0 := hdpos.ne'
    unfold vbar
    split_ifs with hx0
    · have : x = 0 := le_antisymm hx0 hx
      subst this
      rw [hZ0, hZb0, hW0', hm]
      field_simp
      ring
    · rw [hZ0, hZb0, hW0', hm]
      field_simp
      ring

end AvramDividend.BailOut.DBZAux



open MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤)
    (x : ℝ) (hx : 0 ≤ x) (π : AvramDividend.BailOut.Policy Ω) (hπ : AvramDividend.BailOut.IsDoubleBarrier Lv 0 x π) :
    AvramDividend.BailOut.IsAdmissible Lv q x π ∧
      AvramDividend.BailOut.policyValue P q φ π = ((AvramDividend.BailOut.vbar Lv q φ W 0 x : ℝ) : EReal) :=
  AvramDividend.BailOut.DBZAux.value_zero_core Lv hL hq hW hσ hν x hx π hπ

