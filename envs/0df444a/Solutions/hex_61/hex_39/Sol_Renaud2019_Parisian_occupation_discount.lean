-- Prove2me | solution 1 for Renaud2019.Parisian.occupation_discount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:45:53.784758+00:00
-- url     : https://prove2.me/submissions/76cdf9a6-b409-49cd-9d5b-386c645e070a

import Mathlib.Probability.Distributions.Exponential
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

private theorem expThresholdTail (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) ∧
    expMeasure p (Ici a) = ENNReal.ofReal (Real.exp (-p*a)) := by
  letI : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  have htail : (expMeasure p).real (Ioi a) = Real.exp (-p*a) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hp, if_pos ha]
    simp [Measure.real, neg_mul]
  have ho : expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) := by
    rw [← htail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  letI : NullSingletonClass (expMeasure p) := by
    unfold expMeasure gammaMeasure
    infer_instance
  exact ⟨ho, (measure_congr (Ioi_ae_eq_Ici (μ := expMeasure p)).symm).trans ho⟩

private theorem occupationSections {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    let a := (negativeOccupation U t ω).toReal
    Ioi a ⊆ {e : ℝ | (t : ℝ≥0∞) < occupationRuin U e ω} ∧
    {e : ℝ | 0 ≤ e ∧ (t : ℝ≥0∞) < occupationRuin U e ω} ⊆ Ici a := by
  let A := fun u : ℝ≥0 => negativeOccupation U u ω
  have hmono : Monotone A := by
    intro s u hsu
    exact measure_mono (fun x hx => ⟨hx.1, hx.2.1.trans (show (s : ℝ) ≤ u from hsu), hx.2.2⟩)
  have ha (u : ℝ≥0) : A u ≤ (u : ℝ≥0∞) := by
    calc
      A u ≤ volume (Ioc 0 (u : ℝ)) := measure_mono (fun x hx => ⟨hx.1, hx.2.1⟩)
      _ = (u : ℝ≥0∞) := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
  have hfinite (u : ℝ≥0) : A u ≠ ⊤ := ne_of_lt ((ha u).trans_lt ENNReal.coe_lt_top)
  have hdiff (s u : ℝ≥0) :
      A u ≤ A s + ENNReal.ofReal ((u : ℝ) - s) := by
    rw [← Real.volume_Ioc]
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases h : x ≤ (s : ℝ)
    · exact Or.inl ⟨hx.1, h, hx.2.2⟩
    · exact Or.inr ⟨lt_of_not_ge h, hx.2.1⟩
  change Ioi (A t).toReal ⊆ _ ∧ _ ⊆ Ici (A t).toReal
  constructor
  · intro e he
    change (A t).toReal < e at he
    let d : ℝ≥0 := Real.toNNReal ((e - (A t).toReal) / 2)
    have hd : 0 < (e - (A t).toReal) / 2 := by linarith
    have hdc : (d : ℝ) = (e - (A t).toReal) / 2 := Real.coe_toNNReal _ hd.le
    have hdp : 0 < d := by
      exact_mod_cast (show (0 : ℝ) < d by rw [hdc]; exact hd)
    have htd : (t : ℝ≥0∞) < ((t+d : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (show t < t+d from lt_add_of_pos_right _ hdp)
    refine htd.trans_le ?_
    unfold occupationRuin
    refine le_iInf (fun u => le_iInf (fun hu => ?_))
    by_contra hn
    have hule : u ≤ t+d := le_of_lt (by exact_mod_cast (lt_of_not_ge hn))
    have hub := (hmono hule).trans (hdiff t (t+d))
    have hb : A t + ENNReal.ofReal (((t+d : ℝ≥0) : ℝ)-t) ≤ ENNReal.ofReal e := by
      conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (hfinite t)]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg]
      · apply ENNReal.ofReal_le_ofReal
        push_cast
        rw [hdc]
        linarith
      · push_cast
        linarith [d.coe_nonneg]
    exact (not_lt_of_ge (hub.trans hb)) hu.2
  · intro e h
    change 0 ≤ e ∧ (t : ℝ≥0∞) < occupationRuin U e ω at h
    change (A t).toReal ≤ e
    by_contra hn
    have he : e < (A t).toReal := lt_of_not_ge hn
    have ht : 0 < t := by
      by_contra hnt
      have ht0 : t = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnt)
      have hz : A t = 0 := by simpa [ht0] using ha t
      simp [hz] at he
      exact (not_le_of_gt he) h.1
    have hlt : ENNReal.ofReal e < A t := by
      rw [← ENNReal.ofReal_toReal (hfinite t)]
      exact (ENNReal.ofReal_lt_ofReal_iff (h.1.trans_lt he)).2 he
    exact (not_lt_of_ge (iInf_le_of_le t (iInf_le_of_le ⟨ht,hlt⟩ le_rfl))) h.2

private theorem occupationSurvival {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (p : ℝ) (hp : 0 < p)
    (hopen : Ioi (negativeOccupation U t ω).toReal ⊆
      {e : ℝ | (t : ℝ≥0∞) < occupationRuin U e ω})
    (hclosed : {e : ℝ | 0 ≤ e ∧ (t : ℝ≥0∞) < occupationRuin U e ω} ⊆
      Ici (negativeOccupation U t ω).toReal)
    (htail : ∀ a : ℝ, 0 ≤ a →
      expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) ∧
      expMeasure p (Ici a) = ENNReal.ofReal (Real.exp (-p*a))) :
    exponentialThreshold p {e : ℝ | (t : ℝ≥0∞) < occupationRuin U e ω} =
      ENNReal.ofReal (Real.exp (-p*(negativeOccupation U t ω).toReal)) := by
  let A := {e : ℝ | (t : ℝ≥0∞) < occupationRuin U e ω}
  let a := (negativeOccupation U t ω).toReal
  let μ := exponentialThreshold p
  have hn : μ (Iio (0 : ℝ)) = 0 := by
    change (gammaMeasure 1 p) (Iio (0 : ℝ)) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hcut : μ (A ∩ Ici 0) = μ A := by
    apply measure_eq_measure_of_null_sdiff inter_subset_left
    apply measure_mono_null _ hn
    intro e h
    change e < (0 : ℝ)
    exact lt_of_not_ge (fun (he : (0 : ℝ) ≤ e) => h.2 ⟨h.1, he⟩)
  have hh := htail a ENNReal.toReal_nonneg
  apply le_antisymm
  · rw [← hcut, ← hh.2]
    exact measure_mono (fun _ hx => hclosed ⟨hx.2, hx.1⟩)
  · rw [← hh.1]
    exact measure_mono hopen

private theorem occupationTonelli {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (μ : Measure ℝ) [SFinite μ] (p q : ℝ) (hp : 0 < p)
    (hs : ∀ t : ℝ≥0,
      exponentialThreshold p {e : ℝ | (t : ℝ≥0∞) < occupationRuin U e ω}
        = ENNReal.ofReal (Real.exp (-p*(negativeOccupation U t ω).toReal))) :
    (∫⁻ e, ∫⁻ t in beforeClock (occupationRuin U e ω),
      ENNReal.ofReal (Real.exp (-q*t)) ∂μ ∂exponentialThreshold p) =
    ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal)) ∂μ := by
  letI : IsProbabilityMeasure (exponentialThreshold p) := isProbabilityMeasure_expMeasure hp
  have hm : Monotone (fun e => occupationRuin U e ω) := by
    intro e₁ e₂ he
    unfold occupationRuin
    exact le_iInf (fun t => le_iInf (fun ht =>
      iInf_le_of_le t (iInf_le_of_le ⟨ht.1, (ENNReal.ofReal_le_ofReal he).trans_lt ht.2⟩ le_rfl)))
  let A : Set (ℝ × ℝ) := {w | 0 ≤ w.2 ∧ ENNReal.ofReal w.2 < occupationRuin U w.1 ω}
  have hA : MeasurableSet A := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hm.measurable.comp measurable_fst))
  let G (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hg : Measurable G := by dsimp [G]; fun_prop
  let H (e t : ℝ) := A.indicator (fun w => G w.2) (e,t)
  have hH : Measurable (Function.uncurry H) := (hg.comp measurable_snd).indicator hA
  calc
    _ = ∫⁻ e, ∫⁻ t, H e t ∂μ ∂exponentialThreshold p := by
      apply lintegral_congr
      intro e
      have hB : MeasurableSet (beforeClock (occupationRuin U e ω)) :=
        (measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      rw [← lintegral_indicator hB]
      rfl
    _ = ∫⁻ t, ∫⁻ e, H e t ∂exponentialThreshold p ∂μ :=
      lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ici]
      apply lintegral_congr
      intro t
      by_cases ht : 0 ≤ t
      · let B := {e : ℝ | (t.toNNReal : ℝ≥0∞) < occupationRuin U e ω}
        have hB : MeasurableSet B := measurableSet_lt measurable_const hm.measurable
        have hTB : ENNReal.ofReal t = (t.toNNReal : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ht]
        have heq : (fun e => H e t) = B.indicator (fun _ => G t) := by
          funext e
          by_cases h : e ∈ B <;> simp [H, A, B, Set.indicator, ht, hTB, B] at h ⊢ <;> aesop
        rw [heq, lintegral_indicator_const hB, hs]
        rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
        dsimp [G]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp [sub_eq_add_neg, neg_mul]
      · have heq : (fun e => H e t) = 0 := by
          funext e
          simp [H, A, ht]
        rw [heq, Set.indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht)]
        exact lintegral_zero

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    IsProbabilityMeasure (exponentialThreshold p) ∧
    ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      clockPolicyValue L p q x D = occupationPolicyValue L p q x D := by
  refine ⟨isProbabilityMeasure_expMeasure hp, ?_⟩
  intro x D hD
  unfold clockPolicyValue occupationPolicyValue
  apply lintegral_congr
  intro ω
  let U := riskProcess L x D
  letI : SFinite (dividendMeasure D ω) := by
    unfold dividendMeasure
    split <;> infer_instance
  apply occupationTonelli U ω (dividendMeasure D ω) p q hp
  intro t
  obtain ⟨ho, hc⟩ := occupationSections U ω t
  exact occupationSurvival U ω t p hp ho hc (fun a ha => expThresholdTail p a hp ha)
