-- Prove2me | solution 1 for AvramDividend.BailOut.double_barrier_value_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:34:07.417928+00:00
-- url     : https://prove2.me/submissions/530898cf-9b3d-410c-8ec0-c6227c639033

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_b4.hex_8d.Thm_AvramDividend_BailOut_theorem1_double_barrier_expectations


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBVAux

open AvramDividend.BailOut

lemma pathExt_of_neg {A : ℝ≥0 → ℝ} {t : ℝ} (ht : t < 0) : pathExt A t = 0 := by
  simp [pathExt, ht]

lemma pathExt_of_nonneg {A : ℝ≥0 → ℝ} {t : ℝ} (ht : 0 ≤ t) : pathExt A t = A t.toNNReal := by
  simp [pathExt, not_lt.mpr ht]

lemma pathExt_mono {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst
  by_cases hs : s < 0
  · rw [pathExt_of_neg hs]
    by_cases ht : t < 0
    · rw [pathExt_of_neg ht]
    · rw [pathExt_of_nonneg (not_lt.mp ht), ← h0]; exact hA bot_le
  · have ht : 0 ≤ t := le_trans (not_lt.mp hs) hst
    rw [pathExt_of_nonneg (not_lt.mp hs), pathExt_of_nonneg ht]
    exact hA (Real.toNNReal_le_toNNReal hst)

lemma pathExt_nonneg {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) (t : ℝ) :
    0 ≤ pathExt A t := by
  by_cases ht : t < 0
  · rw [pathExt_of_neg ht]
  · rw [pathExt_of_nonneg (not_lt.mp ht), ← h0]; exact hA bot_le

/-- right limit of `pathExt` at negative times -/
lemma rightLim_pathExt_neg {A : ℝ≥0 → ℝ} {t : ℝ} (ht : t < 0) :
    Function.rightLim (pathExt A) t = 0 := by
  apply rightLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  rw [pathExt_of_neg hs.2]

/-- right limit of `pathExt` of a right-continuous path at nonnegative times -/
lemma rightLim_pathExt_rc {A : ℝ≥0 → ℝ}
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    Function.rightLim (pathExt A) t = A t.toNNReal := by
  apply rightLim_eq_of_tendsto
  have h1 : Tendsto (fun s : ℝ => A s.toNNReal) (𝓝[>] t) (𝓝 (A t.toNNReal)) := by
    have hc : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[≥] t.toNNReal) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Real.toNNReal_le_toNNReal (le_of_lt hs)
    exact (hrc t.toNNReal).tendsto.comp hc
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [pathExt_of_nonneg (le_trans ht (le_of_lt hs))]

lemma pathMeasure_eq {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    pathMeasure A = (pathExt_mono hA h0).stieltjesFunction.measure := by
  simp [pathMeasure, pathExt_mono hA h0]

lemma stieltjes_tendsto_atBot {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    Tendsto (pathExt_mono hA h0).stieltjesFunction atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with s hs
  rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg hs]

lemma pathMeasure_Iic {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) (s : ℝ) :
    pathMeasure A (Iic s) = ENNReal.ofReal (Function.rightLim (pathExt A) s) := by
  rw [pathMeasure_eq hA h0, StieltjesFunction.measure_Iic _ (stieltjes_tendsto_atBot hA h0),
    Monotone.stieltjesFunction_eq, sub_zero]

lemma pathMeasure_Iio_zero {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    pathMeasure A (Iio 0) = 0 := by
  have : Iio (0 : ℝ) = ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
    ext s; simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hs)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  apply measure_iUnion_null
  intro n
  rw [pathMeasure_Iic hA h0, rightLim_pathExt_neg (by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith), ENNReal.ofReal_zero]

instance pathMeasure_sigmaFinite (A : ℝ≥0 → ℝ) : SigmaFinite (pathMeasure A) := by
  unfold pathMeasure
  split_ifs
  · infer_instance
  · infer_instance

lemma lintegral_exp_Ici {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ∫⁻ s in Ici t, ENNReal.ofReal (q * Real.exp (-q * s)) = ENNReal.ofReal (Real.exp (-q * t)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hint : IntegrableOn (fun s : ℝ => q * Real.exp (-q * s)) (Ioi t) := by
    have := integrableOn_exp_mul_Ioi (a := -q) (by linarith) t
    exact this.const_mul q
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun s => by positivity)]
  congr 1
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- Stieltjes integration by parts for the discounting kernel:
`∫_{[0,∞)} e^{-qt} dA_t = ∫_0^∞ q e^{-qs} A_s ds` for a monotone right-continuous path with `A 0 = 0`. -/
lemma discountedIntegral_eq_rc {q : ℝ} (hq : 0 < q) {A : ℝ≥0 → ℝ} (hA : Monotone A)
    (h0 : A 0 = 0) (hrc : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) :
    discountedIntegral q A =
      ∫⁻ s in Ici 0, ENNReal.ofReal (q * Real.exp (-q * s)) * ENNReal.ofReal (A s.toNNReal) := by
  set μ := pathMeasure A
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (q * Real.exp (-q * s)) with hg_def
  have hg : Measurable g := by fun_prop
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => if 0 ≤ p.2 ∧ p.1 ≤ p.2 then g p.2 else 0 with hF_def
  have hFm : Measurable F := by
    refine Measurable.ite ?_ (hg.comp measurable_snd) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_fst measurable_snd)
  have key : ∀ t : ℝ, 0 ≤ t → ∫⁻ s, F (t, s) = ENNReal.ofReal (Real.exp (-q * t)) := by
    intro t ht
    have : (fun s => F (t, s)) = (Ici t).indicator g := by
      funext s
      simp only [hF_def, indicator, mem_Ici]
      by_cases hs : t ≤ s
      · simp [hs, le_trans ht hs]
      · simp [hs]
    rw [this, lintegral_indicator measurableSet_Ici, lintegral_exp_Ici hq]
  have key2 : ∀ s : ℝ, ∫⁻ t, F (t, s) ∂μ =
      (Ici (0:ℝ)).indicator (fun s => g s * ENNReal.ofReal (A s.toNNReal)) s := by
    intro s
    by_cases hs : 0 ≤ s
    · have : (fun t => F (t, s)) = (Iic s).indicator (fun _ => g s) := by
        funext t
        simp only [hF_def, indicator, mem_Iic]
        by_cases ht : t ≤ s
        · simp [hs, ht]
        · simp [ht]
      rw [this, lintegral_indicator measurableSet_Iic, setLIntegral_const,
        pathMeasure_Iic hA h0, rightLim_pathExt_rc hrc hs, indicator_of_mem (show s ∈ Ici 0 from hs)]
    · have : (fun t => F (t, s)) = fun _ => 0 := by
        funext t; simp [hF_def, hs]
      rw [this, lintegral_zero, indicator_of_notMem (show s ∉ Ici 0 from hs)]
  have hnull : μ (Iio 0) = 0 := pathMeasure_Iio_zero hA h0
  have hae : ∀ᵐ t ∂μ, t ∉ Iio (0:ℝ) := measure_eq_zero_iff_ae_notMem.mp hnull
  calc discountedIntegral q A = ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂μ := rfl
    _ = ∫⁻ t, (∫⁻ s, F (t, s)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hae] with t ht
        simp only [mem_Iio, not_lt] at ht
        rw [key t ht]
    _ = ∫⁻ s, (∫⁻ t, F (t, s) ∂μ) := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ s, (Ici (0:ℝ)).indicator (fun s => g s * ENNReal.ofReal (A s.toNNReal)) s := by
        simp_rw [key2]
    _ = _ := lintegral_indicator measurableSet_Ici _

/-- joint measurability of a right-continuous process with measurable sections -/
lemma measurable_uncurry_rc {Ω : Type*} [MeasurableSpace Ω] (R : ℝ≥0 → Ω → ℝ)
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => R s ω) (Ici t) t)
    (hmeas : ∀ t, Measurable (R t)) :
    Measurable (fun p : Ω × ℝ => R p.2.toNNReal p.1) := by
  set u : ℕ → ℝ → ℝ := fun n s => ((⌊s * 2 ^ n⌋ : ℝ) + 1) / 2 ^ n with hu
  have hu_gt : ∀ n s, s < u n s := by
    intro n s
    have hp : (0:ℝ) < 2 ^ n := by positivity
    rw [hu]; dsimp only
    rw [lt_div_iff₀ hp]
    exact Int.lt_floor_add_one _
  have hu_le : ∀ n s, u n s ≤ s + 1 / 2 ^ n := by
    intro n s
    have hp : (0:ℝ) < 2 ^ n := by positivity
    rw [hu]; dsimp only
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    have := Int.floor_le (s * 2 ^ n)
    linarith
  have hu_tend : ∀ s, Tendsto (fun n => u n s) atTop (𝓝[≥] s) := by
    intro s
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h2 : Tendsto (fun n : ℕ => s + 1 / 2 ^ n) atTop (𝓝 (s + 0)) := by
        apply tendsto_const_nhds.add
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      rw [add_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun n => le_of_lt (hu_gt n s)) (fun n => hu_le n s)
    · exact Eventually.of_forall fun n => le_of_lt (hu_gt n s)
  refine measurable_of_tendsto_metrizable (f := fun n (p : Ω × ℝ) => R (u n p.2).toNNReal p.1)
    (fun n => ?_) ?_
  · -- measurable approximant
    have hK : Measurable (fun p : Ω × ℤ => R (((p.2 : ℝ) + 1) / 2 ^ n).toNNReal p.1) :=
      measurable_from_prod_countable_left (fun k => by simpa using hmeas ((((k : ℤ) : ℝ) + 1) / 2 ^ n).toNNReal)
    have hfl : Measurable (fun p : Ω × ℝ => (p.1, ⌊p.2 * 2 ^ n⌋)) :=
      measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _))
    exact hK.comp hfl
  · rw [tendsto_pi_nhds]
    intro p
    have hc : Tendsto (fun n => (u n p.2).toNNReal) atTop (𝓝[≥] p.2.toNNReal) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_real_toNNReal.tendsto p.2).comp
          ((hu_tend p.2).mono_right nhdsWithin_le_nhds)
      · exact Eventually.of_forall fun n => Real.toNNReal_le_toNNReal (le_of_lt (hu_gt n p.2))
    exact (hrc p.1 p.2.toNNReal).tendsto.comp hc

lemma measurable_discountedIntegral {Ω : Type*} [MeasurableSpace Ω] {q : ℝ} (hq : 0 < q)
    (R : ℝ≥0 → Ω → ℝ) (hmono : ∀ ω, Monotone (fun t => R t ω)) (h0 : ∀ ω, R 0 ω = 0)
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => R s ω) (Ici t) t)
    (hmeas : ∀ t, Measurable (R t)) :
    Measurable (fun ω => discountedIntegral q (fun t => R t ω)) := by
  have : (fun ω => discountedIntegral q (fun t => R t ω)) = fun ω =>
      ∫⁻ s in Ici 0, ENNReal.ofReal (q * Real.exp (-q * s)) *
        ENNReal.ofReal (R s.toNNReal ω) := by
    funext ω
    exact discountedIntegral_eq_rc hq (hmono ω) (h0 ω) (hrc ω)
  rw [this]
  apply Measurable.lintegral_prod_right'
    (f := fun p : Ω × ℝ => ENNReal.ofReal (q * Real.exp (-q * p.2)) *
      ENNReal.ofReal (R p.2.toNNReal p.1))
  exact (by fun_prop : Measurable fun p : Ω × ℝ => ENNReal.ofReal (q * Real.exp (-q * p.2))).mul
    (ENNReal.measurable_ofReal.comp (measurable_uncurry_rc R hrc hmeas))

end AvramDividend.BailOut.DBVAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBVAux

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- the shifted policy: remove the lump sum `c` paid at time `0` -/
noncomputable def shiftPolicy (π : Policy Ω) (c : ℝ) : Policy Ω :=
  ⟨fun t ω => if t = 0 then 0 else max (π.L t ω - c) 0, π.R⟩

lemma Iic_zero_nnreal : Iic (0 : ℝ≥0) = {0} := by
  ext t; simp only [mem_Iic, mem_singleton_iff]
  exact ⟨fun h => le_antisymm h bot_le, fun h => h.le⟩

lemma shiftPolicy_isPolicy {π : Policy Ω} (hπ : IsPolicy 𝓕 π) (c : ℝ) :
    IsPolicy 𝓕 (shiftPolicy π c) := by
  obtain ⟨hLm, hRm, hL0, hR0, hLc, hRc, hLa, hRa⟩ := hπ
  refine ⟨?_, hRm, ?_, hR0, ?_, hRc, ?_, hRa⟩
  · intro ω s t hst
    simp only [shiftPolicy]
    by_cases hs : s = 0
    · simp only [hs, if_true]
      split_ifs <;> simp
    · have ht : t ≠ 0 := by
        intro ht; apply hs; rw [ht] at hst; exact le_antisymm hst bot_le
      simp only [hs, ht, if_false]
      exact max_le_max (sub_le_sub_right (hLm ω hst) c) le_rfl
  · intro ω; simp [shiftPolicy]
  · intro ω t
    by_cases ht : t = 0
    · rw [ht, Iic_zero_nnreal]
      exact continuousWithinAt_singleton (f := fun s => (shiftPolicy π c).L s ω) (x := (0:ℝ≥0))
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hcw : ContinuousWithinAt (fun s => max (π.L s ω - c) 0) (Iic t) t :=
        ((hLc ω t).sub continuousWithinAt_const).max continuousWithinAt_const
      apply hcw.congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htpos)] with s hs
        simp [shiftPolicy, (ne_of_gt (show (0:ℝ≥0) < s from hs))]
      · simp [shiftPolicy, ht]
  · intro t
    by_cases ht : t = 0
    · simp only [shiftPolicy, ht, if_true]; exact measurable_const
    · simp only [shiftPolicy, ht, if_false]
      have hm : Measurable[𝓕 t] (π.L t) := hLa t
      exact (hm.sub_const c).max measurable_const

/-- the Stieltjes measure has an atom of size `rightLim` at `0` -/
lemma pathMeasure_singleton_zero {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    pathMeasure A {0} = ENNReal.ofReal (Function.rightLim (pathExt A) 0) := by
  rw [pathMeasure_eq hA h0, StieltjesFunction.measure_singleton, Monotone.stieltjesFunction_eq]
  congr 1
  have : Function.leftLim (pathExt_mono hA h0).stieltjesFunction 0 = 0 := by
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Monotone.stieltjesFunction_eq, rightLim_pathExt_neg hs]
  rw [this, sub_zero]

section good
variable {L L' : ℝ≥0 → ℝ} {c : ℝ}

lemma rightLim_shift (hL : Monotone L) (hL0 : L 0 = 0)
    (hL' : ∀ t : ℝ≥0, 0 < t → L' t = L t - c) {t : ℝ} (ht : 0 ≤ t) :
    Function.rightLim (pathExt L') t = Function.rightLim (pathExt L) t - c := by
  apply rightLim_eq_of_tendsto
  apply (((pathExt_mono hL hL0).tendsto_rightLim t).sub_const c).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt ht hs
  rw [pathExt_of_nonneg hs0.le, pathExt_of_nonneg hs0.le,
    hL' _ (Real.toNNReal_pos.mpr hs0)]

/-- decomposition of the Stieltjes measure after removing the initial lump sum -/
lemma pathMeasure_shift (hL : Monotone L) (hL0 : L 0 = 0) (hL'm : Monotone L') (hL'0 : L' 0 = 0)
    (hL' : ∀ t : ℝ≥0, 0 < t → L' t = L t - c) (hc : 0 ≤ c)
    (hr0 : Function.rightLim (pathExt L) 0 = c) :
    pathMeasure L = pathMeasure L' + ENNReal.ofReal c • Measure.dirac 0 := by
  set F := Function.rightLim (pathExt L)
  set F' := Function.rightLim (pathExt L')
  have hF'pos : ∀ u : ℝ, 0 ≤ u → F' u = F u - c := fun u hu => rightLim_shift hL hL0 hL' hu
  have hFneg : ∀ u : ℝ, u < 0 → F u = 0 := fun u hu => rightLim_pathExt_neg hu
  have hF'neg : ∀ u : ℝ, u < 0 → F' u = 0 := fun u hu => rightLim_pathExt_neg hu
  have hFmono : Monotone F := (pathExt_mono hL hL0).stieltjesFunction.mono
  have hIoc : ∀ s t : ℝ, pathMeasure L (Ioc s t) = ENNReal.ofReal (F t - F s) := by
    intro s t
    rw [pathMeasure_eq hL hL0, StieltjesFunction.measure_Ioc]; rfl
  have hIoc' : ∀ s t : ℝ, pathMeasure L' (Ioc s t) = ENNReal.ofReal (F' t - F' s) := by
    intro s t
    rw [pathMeasure_eq hL'm hL'0, StieltjesFunction.measure_Ioc]; rfl
  apply Measure.ext_of_Ioc'
  · intro s t _; rw [hIoc]; exact ENNReal.ofReal_ne_top
  · intro s t hst
    rw [Measure.add_apply, Measure.smul_apply, hIoc, hIoc',
      Measure.dirac_apply' _ measurableSet_Ioc, smul_eq_mul]
    by_cases hs : 0 ≤ s
    · have h0 : (0:ℝ) ∉ Ioc s t := fun h => absurd h.1 (not_lt.mpr hs)
      rw [indicator_of_notMem h0, mul_zero, add_zero, hF'pos s hs, hF'pos t (hs.trans hst.le)]
      ring_nf
    · push Not at hs
      by_cases ht : 0 ≤ t
      · have h0 : (0:ℝ) ∈ Ioc s t := ⟨hs, ht⟩
        rw [indicator_of_mem h0, Pi.one_apply, mul_one, hF'pos t ht, hF'neg s hs, hFneg s hs]
        have hFt : c ≤ F t := hr0 ▸ hFmono ht
        rw [sub_zero, sub_zero, ← ENNReal.ofReal_add (by linarith) hc]
        ring_nf
      · push Not at ht
        have h0 : (0:ℝ) ∉ Ioc s t := fun h => absurd h.2 (not_le.mpr ht)
        rw [indicator_of_notMem h0, mul_zero, add_zero, hF'neg s hs, hF'neg t ht, hFneg s hs,
          hFneg t ht]

lemma discountedIntegral_shift {q : ℝ} (hL : Monotone L) (hL0 : L 0 = 0) (hL'm : Monotone L')
    (hL'0 : L' 0 = 0) (hL' : ∀ t : ℝ≥0, 0 < t → L' t = L t - c) (hc : 0 ≤ c)
    (hr0 : Function.rightLim (pathExt L) 0 = c) :
    discountedIntegral q L = discountedIntegral q L' + ENNReal.ofReal c := by
  unfold discountedIntegral
  rw [pathMeasure_shift hL hL0 hL'm hL'0 hL' hc hr0, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac]
  simp

end good

end AvramDividend.BailOut.DBVAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DBVAux

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma R_ae_finite [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q) {π : Policy Ω}
    (hπ : IsPolicy 𝓕 π) (hfin : ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, discountedIntegral q (fun t => π.R t ω) < ⊤ := by
  obtain ⟨-, hRm, -, hR0, -, hRc, -, hRa⟩ := hπ
  have hmeas : ∀ t, Measurable (π.R t) := fun t => (hRa t).mono (𝓕.le t) le_rfl
  exact ae_lt_top (measurable_discountedIntegral hq π.R hRm hR0 hRc hmeas) hfin

lemma ne_top_of_coe_eq {e : ℝ≥0∞} {r : ℝ} (h : (e : EReal) = (r : EReal)) : e ≠ ⊤ := by
  intro he; rw [he] at h; simp at h

lemma admissible_of_db [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) {q a x : ℝ}
    (hq : 0 < q) {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π)
    (hfin : ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P ≠ ⊤) : IsAdmissible Lv q x π := by
  refine ⟨hπ.1, ?_, R_ae_finite hq hπ.1 hfin⟩
  filter_upwards [hπ.2] with ω hω
  exact fun t ht => (hω.1 t ht).1

theorem value_pos_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω)
    (hπ : IsDoubleBarrier Lv a x π) :
    IsAdmissible Lv q x π ∧ policyValue P q φ π = ((vbar Lv q φ W a x : ℝ) : EReal) := by
  rcases le_or_gt x a with hxa | hxa
  · obtain ⟨h1, h2⟩ := theorem1_double_barrier_expectations Lv hL hq hW a x ha ⟨hx, hxa⟩ π hπ
    refine ⟨admissible_of_db Lv hq hπ (ne_top_of_coe_eq h2), ?_⟩
    unfold policyValue
    rw [h1, h2]
    simp only [vbar, hxa, if_true]
    rw [← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    ring
  · -- remove the initial lump sum
    set c := x - a with hc_def
    have hc : 0 < c := by rw [hc_def]; linarith
    obtain ⟨hpol, hae⟩ := hπ
    obtain ⟨hLm, hRm, hL0, hR0, hLc, hRc, hLa, hRa⟩ := hpol
    set π' := shiftPolicy π c with hπ'_def
    -- good-set facts
    have hgood : ∀ᵐ ω ∂P, Function.rightLim (pathExt (fun t => π.L t ω)) 0 = c := by
      filter_upwards [hae] with ω hω
      obtain ⟨-, hB, hC, -, -⟩ := hω
      have hB0 := hB 0 le_rfl
      simp only [controlledRight, Real.toNNReal_zero, Lv.X_zero, hR0, add_zero] at hB0
      have hge : c ≤ Function.rightLim (pathExt (fun t => π.L t ω)) 0 := by
        rw [hc_def]; linarith [hB0.2]
      have hatom := pathMeasure_singleton_zero (hLm ω) (hL0 ω)
      by_contra hne
      have hlt : c < Function.rightLim (pathExt (fun t => π.L t ω)) 0 := lt_of_le_of_ne hge (Ne.symm hne)
      -- then `V_{0+} ≠ a`, so `{0}` lies in the complement of the carrier
      have hV : x + Lv.X (0:ℝ).toNNReal ω - Function.rightLim (pathExt (fun t => π.L t ω)) 0 +
          π.R (0:ℝ).toNNReal ω ≠ a := by
        simp only [Real.toNNReal_zero, Lv.X_zero, hR0, add_zero]
        intro h; rw [hc_def] at hlt; linarith
      have hsub : ({0} : Set ℝ) ⊆ {t : ℝ | 0 ≤ t ∧ controlledRight Lv x π t ω = a}ᶜ := by
        intro t ht
        rw [mem_singleton_iff] at ht
        subst ht
        simp only [mem_compl_iff, mem_setOf_eq, not_and]
        intro _; exact hV
      have := measure_mono_null hsub hC
      rw [hatom, ENNReal.ofReal_eq_zero] at this
      linarith
    have hshift : ∀ ω, Function.rightLim (pathExt (fun t => π.L t ω)) 0 = c →
        ∀ t : ℝ≥0, 0 < t → π'.L t ω = π.L t ω - c := by
      intro ω hω t ht
      have hle : c ≤ π.L t ω := by
        rw [← hω]
        have := (pathExt_mono (hLm ω) (hL0 ω)).rightLim_le (show (0:ℝ) < (t:ℝ) from ht)
        rwa [pathExt_of_nonneg (NNReal.coe_nonneg t), Real.toNNReal_coe] at this
      simp only [hπ'_def, shiftPolicy, (ne_of_gt ht), if_false]
      exact max_eq_left (by linarith)
    have hpol' : IsPolicy 𝓕 π' :=
      shiftPolicy_isPolicy ⟨hLm, hRm, hL0, hR0, hLc, hRc, hLa, hRa⟩ c
    have hL'm : ∀ ω, Monotone (fun t => π'.L t ω) := hpol'.1
    have hL'0 : ∀ ω, π'.L 0 ω = 0 := hpol'.2.2.1
    -- controlled processes agree
    have hcr : ∀ ω, Function.rightLim (pathExt (fun t => π.L t ω)) 0 = c → ∀ t : ℝ, 0 ≤ t →
        controlledRight Lv a π' t ω = controlledRight Lv x π t ω := by
      intro ω hω t ht
      simp only [controlledRight]
      rw [rightLim_shift (hLm ω) (hL0 ω) (hshift ω hω) ht]
      simp only [hπ'_def, shiftPolicy, hc_def]
      ring
    have hcv : ∀ ω, Function.rightLim (pathExt (fun t => π.L t ω)) 0 = c → ∀ t : ℝ≥0, 0 < t →
        controlled Lv a π' t ω = controlled Lv x π t ω := by
      intro ω hω t ht
      simp only [controlled]
      rw [hshift ω hω t ht]
      simp only [hπ'_def, shiftPolicy, hc_def]
      ring
    have hdb' : IsDoubleBarrier Lv a a π' := by
      refine ⟨hpol', ?_⟩
      filter_upwards [hae, hgood] with ω hω hg
      obtain ⟨hA, hB, hC, hD, hE⟩ := hω
      have hmeas := pathMeasure_shift (hLm ω) (hL0 ω) (hL'm ω) (hL'0 ω) (hshift ω hg) hc.le hg
      have hle : pathMeasure (fun t => π'.L t ω) ≤ pathMeasure (fun t => π.L t ω) := by
        rw [hmeas]; exact Measure.le_add_right le_rfl
      have hset : ∀ b : ℝ, {t : ℝ | 0 ≤ t ∧ controlledRight Lv a π' t ω = b} =
          {t : ℝ | 0 ≤ t ∧ controlledRight Lv x π t ω = b} := by
        intro b; ext t; simp only [mem_setOf_eq]
        constructor
        · rintro ⟨ht, h⟩; exact ⟨ht, (hcr ω hg t ht) ▸ h⟩
        · rintro ⟨ht, h⟩; exact ⟨ht, (hcr ω hg t ht).symm ▸ h⟩
      refine ⟨fun t ht => (hcv ω hg t ht) ▸ hA t ht, fun t ht => (hcr ω hg t ht) ▸ hB t ht, ?_, ?_, ?_⟩
      · rw [hset]; exact measure_mono_null (le_refl _) (le_antisymm ((hle _).trans hC.le) bot_le)
      · rw [hset]; exact hD
      · exact hE.mono_ac (Measure.absolutelyContinuous_of_le hle) Measure.AbsolutelyContinuous.rfl
    obtain ⟨h1, h2⟩ := theorem1_double_barrier_expectations Lv hL hq hW a a ha ⟨ha.le, le_rfl⟩ π' hdb'
    have hR' : (fun ω => discountedIntegral q (fun t => π'.R t ω)) =
        fun ω => discountedIntegral q (fun t => π.R t ω) := rfl
    have hLint : ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P =
        ∫⁻ ω, discountedIntegral q (fun t => π'.L t ω) ∂P + ENNReal.ofReal c := by
      calc ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P
          = ∫⁻ ω, (discountedIntegral q (fun t => π'.L t ω) + ENNReal.ofReal c) ∂P := by
            apply lintegral_congr_ae
            filter_upwards [hgood] with ω hg
            exact discountedIntegral_shift (hLm ω) (hL0 ω) (hL'm ω) (hL'0 ω) (hshift ω hg) hc.le hg
        _ = ∫⁻ ω, discountedIntegral q (fun t => π'.L t ω) ∂P + ∫⁻ ω, ENNReal.ofReal c ∂P :=
            lintegral_add_right _ measurable_const
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    have h2' : ((∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P : ℝ≥0∞) : EReal) =
        ((-Zbar q W a - Lv.psiDerivZero / q + Zq q W a / (q * W a) * Zq q W a : ℝ) : EReal) := h2
    refine ⟨admissible_of_db Lv hq ⟨⟨hLm, hRm, hL0, hR0, hLc, hRc, hLa, hRa⟩, hae⟩
      (ne_top_of_coe_eq h2'), ?_⟩
    unfold policyValue
    rw [hLint, EReal.coe_ennreal_add, h1, h2', EReal.coe_ennreal_ofReal, max_eq_left hc.le]
    simp only [vbar, not_le.mpr hxa, if_false, le_refl, if_true]
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    rw [hc_def]
    ring

end AvramDividend.BailOut.DBVAux


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) (π : AvramDividend.BailOut.Policy Ω)
    (hπ : AvramDividend.BailOut.IsDoubleBarrier Lv a x π) :
    AvramDividend.BailOut.IsAdmissible Lv q x π ∧
      AvramDividend.BailOut.policyValue P q φ π =
        ((AvramDividend.BailOut.vbar Lv q φ W a x : ℝ) : EReal) :=
  AvramDividend.BailOut.DBVAux.value_pos_core Lv hL hq hφ hW a ha x hx π hπ

