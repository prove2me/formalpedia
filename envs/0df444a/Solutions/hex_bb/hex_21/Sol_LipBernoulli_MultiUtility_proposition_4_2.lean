-- Prove2me | solution 1 for LipBernoulli.MultiUtility.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:21:57.928698+00:00
-- url     : https://prove2.me/submissions/8c307a1b-a40c-460d-8715-807866ae2754

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace LipBernoulliProp42

open LipBernoulli.MultiUtility

private lemma lintegral_edist_lt_top {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p : Measure X} (hp : p ∈ Delta1 X) (e : X) :
    ∫⁻ x, edist x e ∂p < ∞ := by
  have : IsProbabilityMeasure p := hp.1
  have h1 : ∃ x₀ : X, ∫⁻ x, edist x x₀ ∂p < ∞ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨x₀, ?_⟩
    have hunion : (⋃ n : ℕ, {y : X | edist y x₀ ≤ (n : ℝ≥0∞)}) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, by rw [edist_dist]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using hn.le)⟩
    have hexN : ∃ N : ℕ, 0 < p {y : X | edist y x₀ ≤ (N : ℝ≥0∞)} := by
      by_contra h; push Not at h
      have huniv0 : p Set.univ = 0 := by
        rw [← hunion]; exact measure_iUnion_null fun n => le_antisymm (h n) zero_le
      simp at huniv0
    obtain ⟨N, hN_pos⟩ := hexN
    let B : Set X := {y : X | edist y x₀ ≤ (N : ℝ≥0∞)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
    let g : X × X → ℝ≥0∞ := Set.indicator (Set.univ ×ˢ B) (fun z => edist z.1 x₀ - (N : ℝ≥0∞))
    have hg_le : ∀ z : X × X, g z ≤ edist z.1 z.2 := fun z => by
      dsimp only [g]
      by_cases hz : z ∈ Set.univ ×ˢ B
      · rw [Set.indicator_of_mem hz]
        exact tsub_le_iff_right.mpr ((edist_triangle z.1 z.2 x₀).trans (add_le_add_right hz.2 _))
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    have hg_int : ∫⁻ z, g z ∂(p.prod p) = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B := by
      have hmeas_f : Measurable (fun x : X => edist x x₀ - (N : ℝ≥0∞)) :=
        ((continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable).sub measurable_const
      have hg_eq : g = fun z : X × X => (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2 := by
        ext ⟨x, y⟩; by_cases hy : y ∈ B <;> simp [g, hy]
      rw [hg_eq]
      have hprod_meas : Measurable (fun z : X × X =>
          (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2) :=
        (hmeas_f.comp measurable_fst).mul ((measurable_const.indicator hB_meas).comp measurable_snd)
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ (measurable_const.indicator hB_meas),
        lintegral_indicator hB_meas, setLIntegral_const, one_mul, lintegral_mul_const _ hmeas_f]
    have hsub_lt : ∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p < ∞ := by
      have hprod_lt : (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B < ∞ := by
        rw [← hg_int]; exact (lintegral_mono hg_le).trans_lt hp.2
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hN_pos.ne'] at hprod_lt; exact lt_irrefl ∞ hprod_lt
    have hle_add : ∫⁻ x, edist x x₀ ∂p ≤ (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
      calc ∫⁻ x, edist x x₀ ∂p
          ≤ ∫⁻ x, ((edist x x₀ - (N : ℝ≥0∞)) + (N : ℝ≥0∞)) ∂p := lintegral_mono fun x => le_tsub_add
        _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact hle_add.trans_lt (ENNReal.add_lt_top.mpr ⟨hsub_lt, ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top p _)⟩)
  obtain ⟨x₀, hx₀⟩ := h1
  have hle : ∫⁻ x, edist x e ∂p ≤ (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
    calc ∫⁻ x, edist x e ∂p
        ≤ ∫⁻ x, (edist x x₀ + edist x₀ e) ∂p := lintegral_mono fun x => edist_triangle x x₀ e
      _ = (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hx₀, ENNReal.mul_lt_top (edist_lt_top x₀ e) (measure_lt_top p _)⟩)

private lemma integrable_of_lipschitz {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p : Measure X} (hp : p ∈ Delta1 X) {u : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L u) :
    Integrable u p := by
  have : IsProbabilityMeasure p := hp.1
  obtain ⟨e⟩ := ‹Nonempty X›
  refine ⟨hL.continuous.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∫⁻ x, ‖u x‖ₑ ∂p ≤ ENNReal.ofReal |u e| * p Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂p := by
    have hpt : ∀ x : X, ‖u x‖ₑ ≤ ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e := fun x => by
      have h1 : |u x| ≤ |u e| + (L : ℝ) * dist x e := by
        have hlip := hL.dist_le_mul x e; rw [Real.dist_eq] at hlip
        linarith [abs_sub_abs_le_abs_sub (u x) (u e)]
      calc ‖u x‖ₑ = ENNReal.ofReal |u x| := by rw [Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (|u e| + (L : ℝ) * dist x e) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e := by
            rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg L.coe_nonneg dist_nonneg),
              ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
    have hm : Measurable (fun x : X => edist x e) :=
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
    have hmL : Measurable (fun x : X => (L : ℝ≥0∞) * edist x e) := measurable_const.mul hm
    calc ∫⁻ x, ‖u x‖ₑ ∂p ≤ ∫⁻ x, (ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e) ∂p := lintegral_mono hpt
      _ = ENNReal.ofReal |u e| * p Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂p := by
          rw [lintegral_add_right _ hmL, lintegral_const, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top p _),
     ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_edist_lt_top hp e)⟩)

private lemma mix_mem_delta1 {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mix t p q ∈ Delta1 X := by
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  have hprob : IsProbabilityMeasure (mix t p q) := by
    refine ⟨?_⟩
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ht0, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  obtain ⟨e⟩ := ‹Nonempty X›
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have hed_mix : ∫⁻ x, edist x e ∂(mix t p q) < ∞ := by
    simp only [mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top hp e),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top hq e)⟩
  have h1 : ∫⁻ z, edist z.1 e ∂((mix t p q).prod (mix t p q)) =
      (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ := by
    rw [lintegral_prod (fun z : X × X => edist z.1 e) (hm.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hm]
  have h2 : ∫⁻ z, edist z.2 e ∂((mix t p q).prod (mix t p q)) =
      (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by
    rw [lintegral_prod (fun z : X × X => edist z.2 e) (hm.comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const]; exact mul_comm _ _
  have hle : ∫⁻ z, edist z.1 z.2 ∂((mix t p q).prod (mix t p q)) ≤
      (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ +
      (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by
    calc ∫⁻ z, edist z.1 z.2 ∂((mix t p q).prod (mix t p q))
        ≤ ∫⁻ z, (edist z.1 e + edist z.2 e) ∂((mix t p q).prod (mix t p q)) :=
          lintegral_mono fun z => by rw [edist_comm z.2 e]; exact edist_triangle z.1 e z.2
      _ = (∫⁻ z, edist z.1 e ∂((mix t p q).prod (mix t p q))) +
          ∫⁻ z, edist z.2 e ∂((mix t p q).prod (mix t p q)) :=
          lintegral_add_right _ (hm.comp measurable_snd)
      _ = (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ +
          (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by rw [h1, h2]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hed_mix (measure_lt_top _ _),
     ENNReal.mul_lt_top (measure_lt_top _ _) hed_mix⟩)

private lemma integral_mix {X : Type*} [MeasurableSpace X]
    {p q : Measure X} {u : X → ℝ} (hp : Integrable u p) (hq : Integrable u q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x, u x ∂(mix t p q) = (1 - t) * ∫ x, u x ∂p + t * ∫ x, u x ∂q := by
  unfold mix
  rw [integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top) (hq.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul]

private lemma w1_lt_top {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X) :
    W1 p q < ∞ := by
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  obtain ⟨e⟩ := ‹Nonempty X›
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have h1 : ∫⁻ w, edist w.1 e ∂(p.prod q) = (∫⁻ x, edist x e ∂p) * q Set.univ := by
    rw [lintegral_prod (fun w : X × X => edist w.1 e) (hm.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hm]
  have h2 : ∫⁻ w, edist w.2 e ∂(p.prod q) = p Set.univ * (∫⁻ y, edist y e ∂q) := by
    rw [lintegral_prod (fun w : X × X => edist w.2 e) (hm.comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const]; exact mul_comm _ _
  have hprod_fin : ∫⁻ w, edist w.1 w.2 ∂(p.prod q) < ∞ := by
    have hle : ∫⁻ w, edist w.1 w.2 ∂(p.prod q) ≤
        (∫⁻ x, edist x e ∂p) * q Set.univ + p Set.univ * (∫⁻ y, edist y e ∂q) := by
      calc ∫⁻ w, edist w.1 w.2 ∂(p.prod q)
          ≤ ∫⁻ w, (edist w.1 e + edist w.2 e) ∂(p.prod q) :=
            lintegral_mono fun w => by rw [edist_comm w.2 e]; exact edist_triangle w.1 e w.2
        _ = (∫⁻ w, edist w.1 e ∂(p.prod q)) + ∫⁻ w, edist w.2 e ∂(p.prod q) :=
            lintegral_add_right _ (hm.comp measurable_snd)
        _ = (∫⁻ x, edist x e ∂p) * q Set.univ + p Set.univ * (∫⁻ y, edist y e ∂q) := by rw [h1, h2]
    exact hle.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (lintegral_edist_lt_top hp e) (measure_lt_top q _),
       ENNReal.mul_lt_top (measure_lt_top p _) (lintegral_edist_lt_top hq e)⟩)
  have hle_w1 : W1 p q ≤ ∫⁻ w, edist w.1 w.2 ∂(p.prod q) := by
    unfold W1 RWPI.SqrtLasso.transportCost
    exact iInf₂_le (p.prod q) ⟨inferInstance, Measure.map_fst_prod.trans (by simp), Measure.map_snd_prod.trans (by simp)⟩
  exact hle_w1.trans_lt hprod_fin

private lemma abs_integral_sub_le_w1 {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X)
    {u : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L u) :
    |∫ x, u x ∂p - ∫ x, u x ∂q| ≤ (L : ℝ) * (W1 p q).toReal := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hconst : ∀ x, u x = u x₀ := fun x => by
      have := hL.dist_le_mul x x₀; simp at this; exact this
    simp [hconst, integral_const]
  have hL_ne0 : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hL0
  have hL_netop : (L : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hup : Integrable u p := integrable_of_lipschitz hp hL
  have huq : Integrable u q := integrable_of_lipschitz hq hL
  have hdiv : ENNReal.ofReal |∫ x, u x ∂p - ∫ x, u x ∂q| / (L : ℝ≥0∞) ≤ W1 p q := by
    unfold W1 RWPI.SqrtLasso.transportCost
    refine le_iInf₂ fun π ⟨hπ_prob, hπ_fst, hπ_snd⟩ => ?_
    have : IsProbabilityMeasure π := hπ_prob
    rw [ENNReal.div_le_iff_le_mul (Or.inl hL_ne0) (Or.inl hL_netop), mul_comm]
    have h1 : ∫ x, u x ∂p = ∫ w, u w.1 ∂π := by
      rw [← hπ_fst, integral_map measurable_fst.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    have h2 : ∫ x, u x ∂q = ∫ w, u w.2 ∂π := by
      rw [← hπ_snd, integral_map measurable_snd.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    have hint1 : Integrable (fun w : X × X => u w.1) π := by
      have h' : Integrable u (π.map Prod.fst) := by rwa [hπ_fst]
      exact (integrable_map_measure hL.continuous.measurable.aestronglyMeasurable measurable_fst.aemeasurable).mp h'
    have hint2 : Integrable (fun w : X × X => u w.2) π := by
      have h' : Integrable u (π.map Prod.snd) := by rwa [hπ_snd]
      exact (integrable_map_measure hL.continuous.measurable.aestronglyMeasurable measurable_snd.aemeasurable).mp h'
    rw [h1, h2, ← integral_sub hint1 hint2]
    have hnorm : ENNReal.ofReal |∫ w, (u w.1 - u w.2) ∂π| ≤ ∫⁻ w, ‖u w.1 - u w.2‖ₑ ∂π := by
      rw [← Real.enorm_eq_ofReal_abs]
      exact enorm_integral_le_lintegral_enorm _
    have hpt : ∀ w : X × X, ‖u w.1 - u w.2‖ₑ ≤ (L : ℝ≥0∞) * edist w.1 w.2 := fun w => by
      have hlip := hL.dist_le_mul w.1 w.2; rw [Real.dist_eq] at hlip
      calc ‖u w.1 - u w.2‖ₑ = ENNReal.ofReal |u w.1 - u w.2| := by rw [Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal ((L : ℝ) * dist w.1 w.2) := ENNReal.ofReal_le_ofReal hlip
        _ = (L : ℝ≥0∞) * edist w.1 w.2 := by
            rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
    calc ENNReal.ofReal |∫ w, (u w.1 - u w.2) ∂π|
        ≤ ∫⁻ w, ‖u w.1 - u w.2‖ₑ ∂π := hnorm
      _ ≤ ∫⁻ w, (L : ℝ≥0∞) * edist w.1 w.2 ∂π := lintegral_mono hpt
      _ = (L : ℝ≥0∞) * ∫⁻ w, edist w.1 w.2 ∂π :=
          lintegral_const_mul _ continuous_edist.measurable
  have hoff : ENNReal.ofReal |∫ x, u x ∂p - ∫ x, u x ∂q| ≤ (L : ℝ≥0∞) * W1 p q := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hL_ne0) (Or.inl hL_netop)).mp hdiv
  have hfin : (L : ℝ≥0∞) * W1 p q ≠ ∞ :=
    ENNReal.mul_ne_top hL_netop (w1_lt_top hp hq).ne
  have hto := ENNReal.toReal_mono hfin hoff
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hto

end LipBernoulliProp42

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (U : Set (X → ℝ)) (hU : ∀ u ∈ U, ∃ L : ℝ≥0, LipschitzWith L u)
    (R : Measure X → Measure X → Prop)
    (hR : ∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X, (R p q ↔ ∀ u ∈ U, ∫ x, u x ∂q ≤ ∫ x, u x ∂p)) :
    IsAffine (Delta1 X) R ∧ IsLipschitzPref R := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    refine ⟨?_, ?_⟩
    · intro p hp q hq r hr t ht0 ht1
      have hpr := LipBernoulliProp42.mix_mem_delta1 hp hr ht0 ht1.le
      have hqr := LipBernoulliProp42.mix_mem_delta1 hq hr ht0 ht1.le
      rw [hR p hp q hq, hR _ hpr _ hqr]
      refine forall₂_congr fun u hu => ?_
      obtain ⟨L, hL⟩ := hU u hu
      have hup := LipBernoulliProp42.integrable_of_lipschitz hp hL
      have huq := LipBernoulliProp42.integrable_of_lipschitz hq hL
      have hur := LipBernoulliProp42.integrable_of_lipschitz hr hL
      rw [LipBernoulliProp42.integral_mix hup hur ht0 ht1.le,
          LipBernoulliProp42.integral_mix huq hur ht0 ht1.le]
      have h1mt : 0 < 1 - t := by linarith
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · intro p hp q hq hnot
      rw [hR q hq p hp] at hnot
      push Not at hnot
      obtain ⟨u, huU, hult⟩ := hnot
      obtain ⟨L, hL⟩ := hU u huU
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        by_contra hL0
        have hL_eq : L = 0 := by
          have : (L : ℝ) ≤ 0 := le_of_not_gt hL0
          exact NNReal.coe_eq_zero.mp (le_antisymm this L.coe_nonneg)
        subst hL_eq
        obtain ⟨x₀⟩ := hne
        have hconst : ∀ x, u x = u x₀ := fun x => by
          have := hL.dist_le_mul x x₀; simp at this; exact this
        have : IsProbabilityMeasure p := hp.1
        have : IsProbabilityMeasure q := hq.1
        have hpeq : ∫ x, u x ∂p = u x₀ := by simp [hconst, integral_const]
        have hqeq : ∫ x, u x ∂q = u x₀ := by simp [hconst, integral_const]
        linarith
      set Δ : ℝ := ∫ x, u x ∂p - ∫ x, u x ∂q
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
      set K : ℝ := Δ / (L : ℝ)
      have hK_pos : 0 < K := div_pos hΔ_pos hL_pos
      refine ⟨K, hK_pos, fun p' hp' q' hq' t ht0 htlt => ?_⟩
      set W : ℝ := (W1 p' q').toReal
      have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
      have hKW_pos : 0 < K + W := by linarith
      have ht1 : t < 1 := htlt.trans_le ((div_le_one hKW_pos).mpr (by linarith))
      have hmix_q := LipBernoulliProp42.mix_mem_delta1 hq hq' ht0 ht1.le
      have hmix_p := LipBernoulliProp42.mix_mem_delta1 hp hp' ht0 ht1.le
      rw [hR _ hmix_q _ hmix_p]
      push Not
      refine ⟨u, huU, ?_⟩
      rw [LipBernoulliProp42.integral_mix (LipBernoulliProp42.integrable_of_lipschitz hq hL)
            (LipBernoulliProp42.integrable_of_lipschitz hq' hL) ht0 ht1.le,
          LipBernoulliProp42.integral_mix (LipBernoulliProp42.integrable_of_lipschitz hp hL)
            (LipBernoulliProp42.integrable_of_lipschitz hp' hL) ht0 ht1.le]
      have hdiff_le : ∫ x, u x ∂q' - ∫ x, u x ∂p' ≤ (L : ℝ) * W := by
        have h1 := LipBernoulliProp42.abs_integral_sub_le_w1 hp' hq' hL
        linarith [(abs_le.mp h1).1]
      have htKW : t * (K + W) < K := (lt_div_iff₀ hKW_pos).mp htlt
      have htW_lt : t * W < (1 - t) * K := by linarith
      have hmul := mul_lt_mul_of_pos_left htW_lt hL_pos
      have hLK : (L : ℝ) * K = Δ := mul_div_cancel₀ Δ hL_pos.ne'
      have htLW : t * ((L : ℝ) * W) < (1 - t) * Δ := by
        calc t * ((L : ℝ) * W) = (L : ℝ) * (t * W) := by ring
          _ < (L : ℝ) * ((1 - t) * K) := hmul
          _ = (1 - t) * ((L : ℝ) * K) := by ring
          _ = (1 - t) * Δ := by rw [hLK]
      have htmul : t * (∫ x, u x ∂q' - ∫ x, u x ∂p') ≤ t * ((L : ℝ) * W) :=
        mul_le_mul_of_nonneg_left hdiff_le ht0
      dsimp only [Δ] at htLW
      linarith
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have hEmpty : ∀ p : Measure X, p ∉ Delta1 X := fun p hp => by
      have : IsProbabilityMeasure p := hp.1
      have h0 : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
      have h1 : p Set.univ = 1 := measure_univ
      rw [h0, measure_empty] at h1
      exact zero_ne_one h1
    exact ⟨fun p hp => False.elim (hEmpty p hp), fun p hp => False.elim (hEmpty p hp)⟩
