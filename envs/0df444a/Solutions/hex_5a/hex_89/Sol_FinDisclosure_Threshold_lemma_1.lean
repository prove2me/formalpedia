-- Prove2me | solution 1 for FinDisclosure.Threshold.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T22:03:21.76863+00:00
-- url     : https://prove2.me/submissions/83bbecc3-73a1-4149-8b8d-08269b306311

import Mathlib
import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

/-- The integral of a nonnegative measurable statistic over a joined measure equals the
average of its posterior integrals; integrability also transfers to the outer measure. -/
theorem join_integral_nonneg
    {X : Type*} [MeasurableSpace X] (η : Measure (Measure X))
    (g : X → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hi : Integrable g η.join) :
    Integrable (fun μ : Measure X => ∫ x, g x ∂μ) η ∧
      (∫ μ : Measure X, (∫ x, g x ∂μ) ∂η) = ∫ x, g x ∂η.join := by
  let f : X → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hg
  have hpost : Measurable (fun μ : Measure X => ∫⁻ x, f x ∂μ) :=
    Measure.measurable_lintegral hf
  have hjoin : (∫⁻ x, f x ∂η.join) = ∫⁻ μ : Measure X, (∫⁻ x, f x ∂μ) ∂η :=
    Measure.lintegral_join hf.aemeasurable
  have hfin : (∫⁻ x, f x ∂η.join) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ h0)).2 hi
  have hfin' : (∫⁻ μ : Measure X, (∫⁻ x, f x ∂μ) ∂η) ≠ ∞ := hjoin ▸ hfin
  have he (μ : Measure X) : (∫ x, g x ∂μ) = (∫⁻ x, f x ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg.aestronglyMeasurable
  constructor
  · simpa only [he] using integrable_toReal_of_lintegral_ne_top hpost.aemeasurable hfin'
  · simp only [he]
    rw [integral_toReal hpost.aemeasurable (ae_lt_top hpost hfin'), hjoin]



open MeasureTheory Set FinDisclosure.Threshold
open scoped ENNReal

theorem continuousOn_lintegral_measurable (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    Measurable (fun μ : Measure ℝ => ∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal (g s) ∂μ) := by
  classical
  let S := Icc (0:ℝ) 1
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (g s)
  have hfp : ContinuousOn f S := ENNReal.continuous_ofReal.comp_continuousOn hg
  have hS : MeasurableSet S := measurableSet_Icc
  have hf : Measurable (S.indicator f) := by
    rw [← Set.piecewise_eq_indicator]
    exact hfp.measurable_piecewise (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ≥0∞)) Sᶜ) hS
  change Measurable (fun μ : Measure ℝ => ∫⁻ s in S, f s ∂μ)
  have h := Measure.measurable_lintegral hf
  simp_rw [lintegral_indicator hS f] at h
  exact h

theorem measurable_postExp (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    Measurable (fun μ : Measure ℝ => postExp μ g) := by
  unfold postExp
  exact ((ENNReal.measurable_toReal).comp (continuousOn_lintegral_measurable g hg)).sub
    ((ENNReal.measurable_toReal).comp (continuousOn_lintegral_measurable (fun s => -g s) hg.neg))

theorem measurable_funded (c : ℝ → ℝ) (I : ℝ) (hc : ContinuousOn c (Icc (0:ℝ) 1)) :
    MeasurableSet {μ : Measure ℝ | I ≤ price c μ} :=
  measurableSet_le measurable_const (measurable_postExp c hc)


theorem join_measure_add {α : Type*} [MeasurableSpace α]
    (τ ν : Measure (Measure α)) : (τ + ν).join = τ.join + ν.join := by
  ext S hS
  simp only [Measure.join_apply hS, Measure.add_apply, lintegral_add_measure]

theorem bayes_two_point_of_mix {prior : Measure ℝ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μh μl : Measure ℝ) (hh : IsProbabilityMeasure μh) (hl : IsProbabilityMeasure μl)
    (hmix : ENNReal.ofReal q • μh + ENNReal.ofReal (1-q) • μl = prior) :
    IsBayesPlausible prior
      (ENNReal.ofReal q • Measure.dirac μh + ENNReal.ofReal (1-q) • Measure.dirac μl) := by
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
    norm_num
  · have hP : MeasurableSet {μ : Measure ℝ | IsProbabilityMeasure μ} := by
      simp only [isProbabilityMeasure_iff]
      exact measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    rw [ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      exact (ae_dirac_iff hP).2 hh
    · apply Measure.ae_smul_measure
      exact (ae_dirac_iff hP).2 hl
  · rw [join_measure_add, Measure.join_smul, Measure.join_smul, Measure.join_dirac, Measure.join_dirac]
    exact hmix




open MeasureTheory Set Filter
open scoped ENNReal

theorem join_measure_mono {α : Type*} [MeasurableSpace α]
    {τ ν : Measure (Measure α)} (h : τ ≤ ν) : τ.join ≤ ν.join := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.join_apply hS, Measure.join_apply hS]
  exact lintegral_mono' h (le_refl _)

theorem join_univ_eq {α : Type*} [MeasurableSpace α] {τ : Measure (Measure α)}
    (hτ : ∀ᵐ μ ∂τ, IsProbabilityMeasure μ) : τ.join univ = τ univ := by
  rw [Measure.join_apply MeasurableSet.univ]
  calc
    (∫⁻ μ, μ univ ∂τ) = ∫⁻ _ : Measure α, (1 : ℝ≥0∞) ∂τ := by
      apply lintegral_congr_ae
      filter_upwards [hτ] with μ hμ
      exact hμ.measure_univ
    _ = τ univ := by simp

theorem join_conditional_parts {α : Type*} [MeasurableSpace α]
    (τ : Measure (Measure α)) (hτ : ∀ᵐ μ ∂τ, IsProbabilityMeasure μ)
    (A : Set (Measure α)) (hA : MeasurableSet A)
    (hA0 : τ A ≠ 0) (hAt : τ A ≠ ∞)
    (hc0 : τ Aᶜ ≠ 0) (hct : τ Aᶜ ≠ ∞) :
    ∃ μh μl : Measure α, IsProbabilityMeasure μh ∧ IsProbabilityMeasure μl ∧
      τ A • μh + τ Aᶜ • μl = τ.join := by
  let Th := τ.restrict A
  let Tl := τ.restrict Aᶜ
  let μh := (τ A)⁻¹ • Th.join
  let μl := (τ Aᶜ)⁻¹ • Tl.join
  have hm (B : Set (Measure α)) : (τ.restrict B).join univ = τ B := by
    rw [join_univ_eq (ae_mono Measure.restrict_le_self hτ), Measure.restrict_apply_univ]
  have H : IsProbabilityMeasure μh := ⟨by
    change ((τ A)⁻¹ • Th.join) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, hm A, ENNReal.inv_mul_cancel hA0 hAt]⟩
  have L : IsProbabilityMeasure μl := ⟨by
    change ((τ Aᶜ)⁻¹ • Tl.join) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, hm Aᶜ, ENNReal.inv_mul_cancel hc0 hct]⟩
  refine ⟨μh,μl,H,L,?_⟩
  have hu : Th + Tl = τ := Measure.restrict_add_restrict_compl hA
  change τ A • ((τ A)⁻¹ • Th.join) + τ Aᶜ • ((τ Aᶜ)⁻¹ • Tl.join) = τ.join
  rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hA0 hAt,ENNReal.mul_inv_cancel hc0 hct,
    one_smul,one_smul,← join_measure_add,hu]




open MeasureTheory Set FinDisclosure.Threshold
open scoped ENNReal

theorem postExp_eq_integral_nonneg (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (0:ℝ) 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) :
    postExp μ g = ∫ x, (Icc (0:ℝ) 1).indicator g x ∂μ := by
  classical
  let S := Icc (0:ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  have hm : Measurable (S.indicator g) := by
    rw [← Set.piecewise_eq_indicator]
    exact hg.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) Sᶜ) hs
  have hn (x : ℝ) : 0 ≤ S.indicator g x := by
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using h0 x hx
    · simp [Set.indicator_of_notMem hx]
  change (∫⁻ x in S, ENNReal.ofReal (g x) ∂μ).toReal -
      (∫⁻ x in S, ENNReal.ofReal (-g x) ∂μ).toReal = ∫ x, S.indicator g x ∂μ
  have hz : (∫⁻ x in S, ENNReal.ofReal (-g x) ∂μ) = 0 := by
    rw [← lintegral_indicator hs]
    have h : S.indicator (fun x => ENNReal.ofReal (-g x)) = 0 := by
      funext x
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (h0 x hx))]
      · simp [Set.indicator_of_notMem hx]
    simp [h]
  have hf : (fun x => ENNReal.ofReal (S.indicator g x)) =
      S.indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hz, ENNReal.toReal_zero, sub_zero,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
    hf, lintegral_indicator hs]

theorem postExp_join_nonneg (η : Measure (Measure ℝ)) [IsFiniteMeasure η.join]
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ C) :
    Integrable (fun μ : Measure ℝ => postExp μ g) η ∧
      (∫ μ : Measure ℝ, postExp μ g ∂η) = postExp η.join g := by
  classical
  let S := Icc (0:ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  have hm : Measurable (S.indicator g) := by
    rw [← Set.piecewise_eq_indicator]
    exact hg.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) Sᶜ) hs
  have hn (x : ℝ) : 0 ≤ S.indicator g x := by
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using (hb x hx).1
    · simp [Set.indicator_of_notMem hx]
  have hi : Integrable (S.indicator g) η.join := by
    apply Integrable.of_bound hm.aestronglyMeasurable C
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using (hb x hx).2
    · simpa [Set.indicator_of_notMem hx] using hC
  simpa only [postExp_eq_integral_nonneg _ g hg (fun x hx => (hb x hx).1)]
    using join_integral_nonneg η (S.indicator g) hm hn hi


theorem prior_price_eq (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam) :
    price c (prior f0) = ∫ r in (0:ℝ)..1, c r * f0 r := by
  rw [price, postExp_eq_integral_nonneg _ _ hS.c_cont (fun x hx => (hS.c_range x hx).1)]
  let S := Icc (0:ℝ) 1
  let ν : Measure ℝ := volume.restrict S
  have hset : MeasurableSet S := measurableSet_Icc
  have hmem : ∀ᵐ x ∂ν, x ∈ S := ae_restrict_mem hset
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (f0 x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hS.f0_cont.aemeasurable hset)
  change (∫ x, S.indicator c x ∂ν.withDensity (fun x => ENNReal.ofReal (f0 x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hfm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hmem] with x hx
  rw [Set.indicator_of_mem hx, ENNReal.toReal_ofReal (hS.f0_nonneg x hx), smul_eq_mul, mul_comm]


theorem postExp_smul_nonneg (μ : Measure ℝ) (r : ℝ≥0∞) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (0:ℝ) 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) :
    postExp (r • μ) g = r.toReal * postExp μ g := by
  simp only [postExp_eq_integral_nonneg _ _ hg h0, integral_smul_measure, smul_eq_mul]

theorem normalised_postExp_integral (η : Measure (Measure ℝ)) [IsFiniteMeasure η.join]
    (r : ℝ≥0∞) (hr0 : r ≠ 0) (hrt : r ≠ ∞)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ C) :
    (∫ μ, postExp μ g ∂η) = r.toReal * postExp (r⁻¹ • η.join) g := by
  rw [(postExp_join_nonneg η g hg C hC hb).2, postExp_smul_nonneg _ _ _ hg
      (fun x hx => (hb x hx).1), ← mul_assoc, ← ENNReal.toReal_mul,
      ENNReal.mul_inv_cancel hr0 hrt, ENNReal.toReal_one, one_mul]

theorem price_integrable_and_average (c f0 : ℝ → ℝ) (I B lam : ℝ)
    (hS : Standing c f0 I B lam) (η : Measure (Measure ℝ)) [IsFiniteMeasure η.join] :
    Integrable (price c) η ∧ (∫ μ, price c μ ∂η) = price c η.join :=
  postExp_join_nonneg η c hS.c_cont 1 (by norm_num) fun x hx =>
    ⟨(hS.c_range x hx).1, (hS.c_range x hx).2.trans hx.2⟩

theorem residual_integrable_and_average (c f0 : ℝ → ℝ) (I B lam : ℝ)
    (hS : Standing c f0 I B lam) (η : Measure (Measure ℝ)) [IsFiniteMeasure η.join] :
    Integrable (fun μ => postExp μ (fun x => x - c x + B)) η ∧
      (∫ μ, postExp μ (fun x => x - c x + B) ∂η) =
        postExp η.join (fun x => x - c x + B) := by
  apply postExp_join_nonneg η _ ((continuousOn_id.sub hS.c_cont).add continuousOn_const)
    (1+B) (by linarith [hS.B_pos])
  intro x hx
  have h := hS.c_range x hx
  change 0 ≤ x-c x+B ∧ x-c x+B ≤ 1+B
  exact ⟨by linarith [hS.B_pos, h.2], by linarith [h.1, hx.2]⟩



open MeasureTheory Set FinDisclosure.Threshold
open scoped ENNReal

noncomputable section

def fundingEvent (c : ℝ → ℝ) (I : ℝ) : Set (Measure ℝ) := {μ | I ≤ price c μ}

theorem value_funded_join (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (τ : Measure (Measure ℝ)) [IsFiniteMeasure τ]
    [IsFiniteMeasure (τ.restrict (fundingEvent c I)).join] :
    value c I B lam τ =
      postExp (τ.restrict (fundingEvent c I)).join (fun s => s - c s + B) +
        lam * (price c (τ.restrict (fundingEvent c I)).join - I * (τ (fundingEvent c I)).toReal) := by
  classical
  let A := fundingEvent c I
  let η := τ.restrict A
  have hA : MeasurableSet A := measurable_funded c I hS.c_cont
  have hp := price_integrable_and_average c f0 I B lam hS η
  have hr := residual_integrable_and_average c f0 I B lam hS η
  have hconst : Integrable (fun _ : Measure ℝ => I) η := integrable_const _
  have hpay : payoff c I B lam =
      A.indicator (fun μ => postExp μ (fun s => s - c s + B) + lam * (price c μ - I)) := by
    funext μ
    by_cases h : I ≤ price c μ
    · have hm : μ ∈ A := h
      simp [payoff, h, Set.indicator_of_mem hm]
    · have hm : μ ∉ A := h
      simp [payoff, h, Set.indicator_of_notMem hm]
  rw [value, hpay, integral_indicator hA]
  change (∫ μ, (postExp μ (fun s => s-c s+B) + lam * (price c μ-I)) ∂η) = _
  have hsub : Integrable (fun μ => price c μ - I) η := hp.1.sub hconst
  have hmul : Integrable (fun μ => lam * (price c μ - I)) η := hsub.const_mul lam
  rw [integral_add hr.1 hmul, integral_const_mul,
    integral_sub hp.1 hconst, hp.2, hr.2, integral_const]
  simp [η, A, MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]

theorem value_two_atoms (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (μh μl : Measure ℝ)
    (hl : price c μl < I) :
    value c I B lam (ENNReal.ofReal q • Measure.dirac μh + ENNReal.ofReal (1-q) • Measure.dirac μl) =
      q * payoff c I B lam μh := by
  classical
  have hm : Measurable (payoff c I B lam) := by
    unfold payoff
    apply Measurable.ite (measurable_funded c I hS.c_cont)
    · exact (measurable_postExp _ ((continuousOn_id.sub hS.c_cont).add continuousOn_const)).add
        (((measurable_postExp c hS.c_cont).sub_const I).const_mul lam)
    · exact measurable_const
  have hd (μ : Measure ℝ) : Integrable (payoff c I B lam) (Measure.dirac μ) :=
    integrable_dirac' hm.stronglyMeasurable (by simp)
  rw [value, integral_add_measure ((hd μh).smul_measure (by simp))
      ((hd μl).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hm.stronglyMeasurable, integral_dirac' _ _ hm.stronglyMeasurable,
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  simp [smul_eq_mul, payoff, not_le.mpr hl]



open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FinDisclosure.Threshold

theorem _root_.solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (hEc : ∫ s in (0:ℝ)..1, c s * f0 s < I)
    (τ : Measure (Measure ℝ)) (hτ : IsBayesPlausible (prior f0) τ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ μh μl : Measure ℝ,
      IsProbabilityMeasure μh ∧ IsProbabilityMeasure μl ∧ μh ≪ volume ∧ μl ≪ volume ∧
      ENNReal.ofReal q • μh + ENNReal.ofReal (1 - q) • μl = prior f0 ∧
      (0 < q → I ≤ price c μh) ∧ price c μl < I ∧
      (0 < q → price c μl < price c (prior f0)) ∧
      IsBayesPlausible (prior f0)
        (ENNReal.ofReal q • Measure.dirac μh + ENNReal.ofReal (1 - q) • Measure.dirac μl) ∧
      value c I B lam
          (ENNReal.ofReal q • Measure.dirac μh + ENNReal.ofReal (1 - q) • Measure.dirac μl) =
        value c I B lam τ := by
  classical
  let A := fundingEvent c I
  let H := τ.restrict A
  let L := τ.restrict Aᶜ
  let a := τ A
  let b := τ Aᶜ
  let q := a.toReal
  have hA : MeasurableSet A := measurable_funded c I hS.c_cont
  letI : IsProbabilityMeasure τ := hτ.1
  letI : IsProbabilityMeasure τ.join := ⟨(join_univ_eq hτ.2.1).trans measure_univ⟩
  have pP : IsProbabilityMeasure (prior f0) := hτ.2.2 ▸ inferInstanceAs (IsProbabilityMeasure τ.join)
  have pAC : prior f0 ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have pI : price c (prior f0) < I := (prior_price_eq c f0 I B lam hS).trans_lt hEc
  have hjH : H.join ≤ τ.join := join_measure_mono Measure.restrict_le_self
  have hjL : L.join ≤ τ.join := join_measure_mono Measure.restrict_le_self
  letI : IsFiniteMeasure H.join := isFiniteMeasure_of_le _ hjH
  letI : IsFiniteMeasure L.join := isFiniteMeasure_of_le _ hjL
  have hHt : a ≠ ∞ := measure_ne_top τ A
  have hLt : b ≠ ∞ := measure_ne_top τ Aᶜ
  have hab : a + b = 1 := (measure_add_measure_compl hA).trans measure_univ
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have habR : q + b.toReal = 1 := by rw [show q = a.toReal from rfl, ← ENNReal.toReal_add hHt hLt, hab, ENNReal.toReal_one]
  have habBalance : b.toReal = 1-q := by linarith
  have hHmass : H.join univ = a :=
    (join_univ_eq (ae_mono Measure.restrict_le_self hτ.2.1)).trans (Measure.restrict_apply_univ _)
  have hLmass : L.join univ = b :=
    (join_univ_eq (ae_mono Measure.restrict_le_self hτ.2.1)).trans (Measure.restrict_apply_univ _)
  have hsum : H + L = τ := Measure.restrict_add_restrict_compl hA
  have hv := value_funded_join c f0 I B lam hS τ
  change value c I B lam τ =
    postExp H.join (fun s => s-c s+B) + lam * (price c H.join - I * q) at hv
  have hph := price_integrable_and_average c f0 I B lam hS H
  have hpl := price_integrable_and_average c f0 I B lam hS L
  have hprice : I * q ≤ price c H.join := by
    rw [← hph.2]
    calc
      I * q = ∫ _ : Measure ℝ, I ∂H := by
        simp [H, a, q, MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const _) hph.1
        (ae_restrict_of_forall_mem hA fun _ hx => hx)
  by_cases ha : a = 0
  · have hz : q = 0 := by simp [q, ha]
    have hzero : H = 0 := Measure.restrict_eq_zero.mpr ha
    have hv0 : value c I B lam τ = 0 := by
      rw [hv, hzero, Measure.join_zero, hz]
      simp [price, postExp]
    refine ⟨q, hq0, by linarith, prior f0, prior f0, pP, pP, pAC, pAC, ?_, ?_, pI, ?_, ?_, ?_⟩
    · simp [hz]
    · intro hp
      linarith
    · intro hp
      linarith
    · apply bayes_two_point_of_mix q hq0 (by linarith)
      · exact pP
      · exact pP
      · simp [hz]
    · rw [value_two_atoms c f0 I B lam hS q hq0 (by linarith) _ _ pI, hz, zero_mul, hv0]
  · have hb : b ≠ 0 := by
      intro hb0
      have hL0 : L = 0 := Measure.restrict_eq_zero.mpr hb0
      have hH : H = τ := by simpa [hL0] using hsum
      have hq1 : q = 1 := by simpa [hb0] using habR
      rw [hH, hτ.2.2, hq1, mul_one] at hprice
      linarith
    have hqpos : 0 < q := ENNReal.toReal_pos ha hHt
    have hblt : 0 < b.toReal := ENNReal.toReal_pos hb hLt
    have hqlt : q < 1 := by linarith
    let μh := a⁻¹ • H.join
    let μl := b⁻¹ • L.join
    have Hprob : IsProbabilityMeasure μh := ⟨by
      change (a⁻¹ • H.join) univ = 1
      rw [Measure.smul_apply, smul_eq_mul, hHmass, ENNReal.inv_mul_cancel ha hHt]⟩
    have Lprob : IsProbabilityMeasure μl := ⟨by
      change (b⁻¹ • L.join) univ = 1
      rw [Measure.smul_apply, smul_eq_mul, hLmass, ENNReal.inv_mul_cancel hb hLt]⟩
    have hHsc : a • μh = H.join := by simp [μh, smul_smul, ENNReal.mul_inv_cancel ha hHt]
    have hLsc : b • μl = L.join := by simp [μl, smul_smul, ENNReal.mul_inv_cancel hb hLt]
    have hqA : ENNReal.ofReal q = a := ENNReal.ofReal_toReal hHt
    have hqB : ENNReal.ofReal (1-q) = b := by rw [← habBalance, ENNReal.ofReal_toReal hLt]
    have hmix : ENNReal.ofReal q • μh + ENNReal.ofReal (1-q) • μl = prior f0 := by
      rw [hqA, hqB, hHsc, hLsc, ← join_measure_add, hsum, hτ.2.2]
    have hHAC : μh ≪ volume :=
      Measure.smul_absolutelyContinuous.trans (hjH.absolutelyContinuous.trans (hτ.2.2.symm ▸ pAC))
    have hLAC : μl ≪ volume :=
      Measure.smul_absolutelyContinuous.trans (hjL.absolutelyContinuous.trans (hτ.2.2.symm ▸ pAC))
    have hposC (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) := (hS.c_range x hx).1
    have hHprice : price c H.join = q * price c μh := by
      rw [← hHsc]
      exact postExp_smul_nonneg μh a c hS.c_cont hposC
    have hLprice : price c L.join = (1-q) * price c μl := by
      rw [← hLsc, price, postExp_smul_nonneg _ _ _ hS.c_cont hposC, habBalance]
      rfl
    have hHigh : I ≤ price c μh := by
      rw [hHprice] at hprice
      exact le_of_mul_le_mul_left (by simpa only [mul_comm q I] using hprice) hqpos
    have hAvg : price c (prior f0) = q * price c μh + (1-q) * price c μl := by
      rw [← hHprice, ← hLprice, ← hph.2, ← hpl.2, ← integral_add_measure hph.1 hpl.1,
        hsum, (price_integrable_and_average c f0 I B lam hS τ).2, hτ.2.2]
    have hLow : price c μl < price c (prior f0) := by
      by_contra hn
      have hdelta : 0 < q * (price c μh - price c (prior f0)) :=
        mul_pos hqpos (sub_pos.mpr (pI.trans_le hHigh))
      have hlow : 0 ≤ (1-q) * (price c μl - price c (prior f0)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (le_of_not_gt hn))
      nlinarith
    have hLowI : price c μl < I := hLow.trans pI
    have hr (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ x-c x+B := by
      linarith [(hS.c_range x hx).2, hS.B_pos]
    have hHres : postExp H.join (fun x => x-c x+B) = q * postExp μh (fun x => x-c x+B) := by
      rw [← hHsc]
      exact postExp_smul_nonneg μh a _ ((continuousOn_id.sub hS.c_cont).add continuousOn_const) hr
    refine ⟨q, hq0, hqlt, μh, μl, Hprob, Lprob, hHAC, hLAC, hmix, fun _ => hHigh, hLowI,
      fun _ => hLow, bayes_two_point_of_mix q hq0 hqlt.le μh μl Hprob Lprob hmix, ?_⟩
    rw [value_two_atoms c f0 I B lam hS q hq0 hqlt.le μh μl hLowI, hv, hHres, hHprice,
      payoff, if_pos hHigh]
    ring

end FinDisclosure.Threshold
