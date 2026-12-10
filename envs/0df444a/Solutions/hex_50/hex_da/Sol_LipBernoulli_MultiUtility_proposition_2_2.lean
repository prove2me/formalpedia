-- Prove2me | solution 1 for LipBernoulli.MultiUtility.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:38:54.889632+00:00
-- url     : https://prove2.me/submissions/44b66c50-ccef-4725-9e32-18474679fea5

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting
import Definitions.hex_23.hex_d0.Def_LipBernoulli_MultiUtility_KR
import Theorems.hex_2d.hex_43.Thm_LipBernoulli_MultiUtility_eq_4_kantorovich_rubinstein

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace LipBernoulliProp22

open LipBernoulli.MultiUtility

/-! ### 1. Moment bounds and integrability for finite measures -/

private lemma lintegral_edist_lt_top_of_prod {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hprod : ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) < ∞) (e : X) :
    ∫⁻ x, edist x e ∂μ < ∞ := by
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hμ_pos : 0 < μ Set.univ := by
    rw [pos_iff_ne_zero]; intro h; exact hμ0 (Measure.measure_univ_eq_zero.mp h)
  have h1 : ∃ x₀ : X, ∫⁻ x, edist x x₀ ∂μ < ∞ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨x₀, ?_⟩
    have hunion : (⋃ n : ℕ, {y : X | edist y x₀ ≤ (n : ℝ≥0∞)}) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, by rw [edist_dist]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using hn.le)⟩
    have hexN : ∃ N : ℕ, 0 < μ {y : X | edist y x₀ ≤ (N : ℝ≥0∞)} := by
      by_contra h; push Not at h
      have huniv0 : μ Set.univ = 0 := by
        rw [← hunion]; exact measure_iUnion_null fun n => le_antisymm (h n) zero_le
      exact hμ_pos.ne' huniv0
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
    have hg_int : ∫⁻ z, g z ∂(μ.prod μ) = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) * μ B := by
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
    have hsub_lt : ∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ < ∞ := by
      have hprod_lt : (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) * μ B < ∞ := by
        rw [← hg_int]; exact (lintegral_mono hg_le).trans_lt hprod
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hN_pos.ne'] at hprod_lt; exact lt_irrefl ∞ hprod_lt
    have hle_add : ∫⁻ x, edist x x₀ ∂μ ≤ (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) + (N : ℝ≥0∞) * μ Set.univ := by
      calc ∫⁻ x, edist x x₀ ∂μ
          ≤ ∫⁻ x, ((edist x x₀ - (N : ℝ≥0∞)) + (N : ℝ≥0∞)) ∂μ := lintegral_mono fun x => le_tsub_add
        _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) + (N : ℝ≥0∞) * μ Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact hle_add.trans_lt (ENNReal.add_lt_top.mpr ⟨hsub_lt, ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top μ _)⟩)
  obtain ⟨x₀, hx₀⟩ := h1
  have hle : ∫⁻ x, edist x e ∂μ ≤ (∫⁻ x, edist x x₀ ∂μ) + edist x₀ e * μ Set.univ := by
    calc ∫⁻ x, edist x e ∂μ
        ≤ ∫⁻ x, (edist x x₀ + edist x₀ e) ∂μ := lintegral_mono fun x => edist_triangle x x₀ e
      _ = (∫⁻ x, edist x x₀ ∂μ) + edist x₀ e * μ Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hx₀, ENNReal.mul_lt_top (edist_lt_top x₀ e) (measure_lt_top μ _)⟩)

private lemma prod_lt_top_of_lintegral_edist {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (e : X) (he : ∫⁻ x, edist x e ∂μ < ∞) :
    ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) < ∞ := by
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have h1 : ∫⁻ z, edist z.1 e ∂(μ.prod μ) = (∫⁻ x, edist x e ∂μ) * μ Set.univ := by
    rw [lintegral_prod (fun z : X × X => edist z.1 e) (hm.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hm]
  have h2 : ∫⁻ z, edist z.2 e ∂(μ.prod μ) = μ Set.univ * (∫⁻ y, edist y e ∂μ) := by
    rw [lintegral_prod (fun z : X × X => edist z.2 e) (hm.comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const]; exact mul_comm _ _
  have hle : ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) ≤
      (∫⁻ x, edist x e ∂μ) * μ Set.univ + μ Set.univ * (∫⁻ y, edist y e ∂μ) := by
    calc ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ)
        ≤ ∫⁻ z, (edist z.1 e + edist z.2 e) ∂(μ.prod μ) :=
          lintegral_mono fun z => by rw [edist_comm z.2 e]; exact edist_triangle z.1 e z.2
      _ = (∫⁻ z, edist z.1 e ∂(μ.prod μ)) + ∫⁻ z, edist z.2 e ∂(μ.prod μ) :=
          lintegral_add_right _ (hm.comp measurable_snd)
      _ = (∫⁻ x, edist x e ∂μ) * μ Set.univ + μ Set.univ * (∫⁻ y, edist y e ∂μ) := by rw [h1, h2]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top he (measure_lt_top μ _), ENNReal.mul_lt_top (measure_lt_top μ _) he⟩)

private lemma integrable_of_lip_finite {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {e : X} (he : ∫⁻ x, edist x e ∂μ < ∞) {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    Integrable f μ := by
  refine ⟨hL.continuous.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have hmL : Measurable (fun x : X => (L : ℝ≥0∞) * edist x e) := measurable_const.mul hm
  have hpt : ∀ x : X, ‖f x‖ₑ ≤ ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e := fun x => by
    have h1 : |f x| ≤ |f e| + (L : ℝ) * dist x e := by
      have hlip := hL.dist_le_mul x e; rw [Real.dist_eq] at hlip
      linarith [abs_sub_abs_le_abs_sub (f x) (f e)]
    calc ‖f x‖ₑ = ENNReal.ofReal |f x| := by rw [Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (|f e| + (L : ℝ) * dist x e) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg L.coe_nonneg dist_nonneg),
            ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
  have hle : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal |f e| * μ Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂μ := by
    calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, (ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal |f e| * μ Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂μ := by
          rw [lintegral_add_right _ hmL, lintegral_const, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _),
     ENNReal.mul_lt_top ENNReal.coe_lt_top he⟩)

/-! ### 2. Signed measure helpers & linearity of `krIntegral` -/

private lemma toSM_eq {X : Type*} [MeasurableSpace X] (p : Measure X) [hp : IsFiniteMeasure p] :
    toSM p = p.toSignedMeasure := by
  unfold toSM; exact dif_pos hp

private lemma totalVariation_toSignedMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.totalVariation = μ := by
  set j := μ.toSignedMeasure.toJordanDecomposition
  have hj_eq : j.toSignedMeasure = μ.toSignedMeasure :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition _
  obtain ⟨A, hA_m, hA_pos, hA_neg⟩ := j.mutuallySingular
  have hneg0 : j.negPart = 0 := by
    ext E hE
    have h1 : j.negPart (E ∩ Aᶜ) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_right).trans hA_neg.le) zero_le
    have h2 : j.negPart (E ∩ A) = 0 := by
      have hposA : j.posPart (E ∩ A) = 0 :=
        le_antisymm ((measure_mono Set.inter_subset_right).trans hA_pos.le) zero_le
      have hval : μ.toSignedMeasure (E ∩ A) = j.toSignedMeasure (E ∩ A) := by rw [hj_eq]
      rw [Measure.toSignedMeasure_apply, if_pos (hE.inter hA_m)] at hval
      change μ.real (E ∩ A) = j.posPart.toSignedMeasure (E ∩ A) - j.negPart.toSignedMeasure (E ∩ A) at hval
      rw [Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply,
          if_pos (hE.inter hA_m), if_pos (hE.inter hA_m)] at hval
      have hposR : j.posPart.real (E ∩ A) = 0 := by simp [Measure.real, hposA]
      have hμR : 0 ≤ μ.real (E ∩ A) := ENNReal.toReal_nonneg
      have hnegR_le : j.negPart.real (E ∩ A) ≤ 0 := by linarith
      have hnegR : j.negPart.real (E ∩ A) = 0 := le_antisymm hnegR_le ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp hnegR |>.resolve_right (measure_ne_top _ _)
    have hsplit : E = (E ∩ A) ∪ (E ∩ Aᶜ) := by ext x; by_cases hx : x ∈ A <;> simp
    rw [hsplit, measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
      (hE.inter hA_m.compl), h1, h2, add_zero]; rfl
  have hpos_eq : j.posPart = μ := by
    ext E hE
    have hval : μ.toSignedMeasure E = j.toSignedMeasure E := by rw [hj_eq]
    change μ.toSignedMeasure E = j.posPart.toSignedMeasure E - j.negPart.toSignedMeasure E at hval
    rw [Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply,
        if_pos hE, if_pos hE, if_pos hE] at hval
    have hnegR : j.negPart.real E = 0 := by simp [Measure.real, hneg0]
    have hreal : j.posPart.real E = μ.real E := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  change j.posPart + j.negPart = μ
  rw [hpos_eq, hneg0, add_zero]

private lemma isFiniteMeasure_ofReal_smul {X : Type*} [MeasurableSpace X]
    (α : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal α • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩

private lemma toSignedMeasure_smul_real {X : Type*} [MeasurableSpace X]
    {α : ℝ} (hα : 0 ≤ α) (μ : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure (ENNReal.ofReal α • μ)] :
    (ENNReal.ofReal α • μ).toSignedMeasure = α • μ.toSignedMeasure := by
  ext E hE
  simp only [Measure.toSignedMeasure_apply, if_pos hE, smul_apply, smul_eq_mul,
    Measure.real, Measure.smul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα]

private lemma totalVariation_diff_le {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    (diff p q).totalVariation ≤ p + q := by
  rw [diff, toSM_eq, toSM_eq, SignedMeasure.totalVariation_eq_variation]
  calc (p.toSignedMeasure - q.toSignedMeasure).variation
      ≤ p.toSignedMeasure.variation + q.toSignedMeasure.variation := VectorMeasure.variation_sub_le
    _ = p.toSignedMeasure.totalVariation + q.toSignedMeasure.totalVariation := by
        simp [SignedMeasure.totalVariation_eq_variation]
    _ = p + q := by rw [totalVariation_toSignedMeasure, totalVariation_toSignedMeasure]

private lemma krIntegral_eq_sub_of_eq {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : SignedMeasure X} {ν₁ ν₂ : Measure X} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hEq : μ = ν₁.toSignedMeasure - ν₂.toSignedMeasure)
    {e : X} (h1 : ∫⁻ x, edist x e ∂ν₁ < ∞) (h2 : ∫⁻ x, edist x e ∂ν₂ < ∞)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral μ f = ∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂ := by
  set μp := μ.toJordanDecomposition.posPart
  set μn := μ.toJordanDecomposition.negPart
  have hle_tv : μ.totalVariation ≤ ν₁ + ν₂ := by
    rw [hEq, SignedMeasure.totalVariation_eq_variation]
    calc (ν₁.toSignedMeasure - ν₂.toSignedMeasure).variation
        ≤ ν₁.toSignedMeasure.variation + ν₂.toSignedMeasure.variation := VectorMeasure.variation_sub_le
      _ = ν₁ + ν₂ := by simp [← SignedMeasure.totalVariation_eq_variation, totalVariation_toSignedMeasure]
  have hed_sum : ∫⁻ x, edist x e ∂(ν₁ + ν₂) < ∞ := by
    rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hed_p : ∫⁻ x, edist x e ∂μp < ∞ :=
    (lintegral_mono' ((Measure.le_add_right le_rfl).trans hle_tv) le_rfl).trans_lt hed_sum
  have hed_n : ∫⁻ x, edist x e ∂μn < ∞ :=
    (lintegral_mono' ((Measure.le_add_left le_rfl).trans hle_tv) le_rfl).trans_lt hed_sum
  have hmeas_eq : μp + ν₂ = μn + ν₁ := by
    ext E hE
    have hval : μ.toJordanDecomposition.toSignedMeasure E = (ν₁.toSignedMeasure - ν₂.toSignedMeasure) E := by
      rw [SignedMeasure.toSignedMeasure_toJordanDecomposition, hEq]
    change μp.toSignedMeasure E - μn.toSignedMeasure E = ν₁.toSignedMeasure E - ν₂.toSignedMeasure E at hval
    simp only [Measure.toSignedMeasure_apply, if_pos hE, Measure.real] at hval
    have hreal : (μp + ν₂).real E = (μn + ν₁).real E := by
      simp only [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hint_p := integrable_of_lip_finite hed_p hL
  have hint_n := integrable_of_lip_finite hed_n hL
  have hint_1 := integrable_of_lip_finite h1 hL
  have hint_2 := integrable_of_lip_finite h2 hL
  have hsum_int : ∫ x, f x ∂(μp + ν₂) = ∫ x, f x ∂(μn + ν₁) := by rw [hmeas_eq]
  rw [integral_add_measure hint_p hint_2, integral_add_measure hint_n hint_1] at hsum_int
  unfold krIntegral; linarith

private lemma krIntegral_smul_diff {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {α : ℝ} (hα : 0 ≤ α) {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral (α • diff p q) f = α * (∫ x, f x ∂p - ∫ x, f x ∂q) := by
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  have : IsFiniteMeasure (ENNReal.ofReal α • p) := isFiniteMeasure_ofReal_smul α p
  have : IsFiniteMeasure (ENNReal.ofReal α • q) := isFiniteMeasure_ofReal_smul α q
  obtain ⟨e⟩ := ‹Nonempty X›
  have h1 : ∫⁻ x, edist x e ∂(ENNReal.ofReal α • p) < ∞ := by
    rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top_of_prod hp.2 e)
  have h2 : ∫⁻ x, edist x e ∂(ENNReal.ofReal α • q) < ∞ := by
    rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top_of_prod hq.2 e)
  have hEq : α • diff p q = (ENNReal.ofReal α • p).toSignedMeasure - (ENNReal.ofReal α • q).toSignedMeasure := by
    rw [diff, toSM_eq, toSM_eq, smul_sub, ← toSignedMeasure_smul_real hα p, ← toSignedMeasure_smul_real hα q]
  rw [krIntegral_eq_sub_of_eq hEq h1 h2 hL, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hα, smul_eq_mul, smul_eq_mul]; ring

private lemma krIntegral_add {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : SignedMeasure X} (hμ : μ ∈ KR X) (hν : ν ∈ KR X)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral (μ + ν) f = krIntegral μ f + krIntegral ν f := by
  obtain ⟨e⟩ := ‹Nonempty X›
  have hμtv : ∫⁻ x, edist x e ∂μ.totalVariation < ∞ := lintegral_edist_lt_top_of_prod hμ.2 e
  have hνtv : ∫⁻ x, edist x e ∂ν.totalVariation < ∞ := lintegral_edist_lt_top_of_prod hν.2 e
  have hμp : ∫⁻ x, edist x e ∂μ.toJordanDecomposition.posPart < ∞ :=
    (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hμtv
  have hμn : ∫⁻ x, edist x e ∂μ.toJordanDecomposition.negPart < ∞ :=
    (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hμtv
  have hνp : ∫⁻ x, edist x e ∂ν.toJordanDecomposition.posPart < ∞ :=
    (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hνtv
  have hνn : ∫⁻ x, edist x e ∂ν.toJordanDecomposition.negPart < ∞ :=
    (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hνtv
  have hEq : μ + ν = (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.posPart).toSignedMeasure -
      (μ.toJordanDecomposition.negPart + ν.toJordanDecomposition.negPart).toSignedMeasure := by
    ext E hE
    have h1 := congrArg (fun s : SignedMeasure X => s E) (SignedMeasure.toSignedMeasure_toJordanDecomposition μ).symm
    have h2 := congrArg (fun s : SignedMeasure X => s E) (SignedMeasure.toSignedMeasure_toJordanDecomposition ν).symm
    change μ E = μ.toJordanDecomposition.posPart.toSignedMeasure E - μ.toJordanDecomposition.negPart.toSignedMeasure E at h1
    change ν E = ν.toJordanDecomposition.posPart.toSignedMeasure E - ν.toJordanDecomposition.negPart.toSignedMeasure E at h2
    simp only [add_apply, sub_apply, Measure.toSignedMeasure_apply, if_pos hE,
      Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1 h2 ⊢
    linarith
  have hsum1 : ∫⁻ x, edist x e ∂(μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.posPart) < ∞ := by
    rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hμp, hνp⟩
  have hsum2 : ∫⁻ x, edist x e ∂(μ.toJordanDecomposition.negPart + ν.toJordanDecomposition.negPart) < ∞ := by
    rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hμn, hνn⟩
  rw [krIntegral_eq_sub_of_eq hEq hsum1 hsum2 hL,
      integral_add_measure (integrable_of_lip_finite hμp hL) (integrable_of_lip_finite hνp hL),
      integral_add_measure (integrable_of_lip_finite hμn hL) (integrable_of_lip_finite hνn hL)]
  unfold krIntegral; ring

private lemma krIntegral_smul {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (c : ℝ) {μ : SignedMeasure X} (hμ : μ ∈ KR X)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral (c • μ) f = c * krIntegral μ f := by
  obtain ⟨e⟩ := ‹Nonempty X›
  have hμtv : ∫⁻ x, edist x e ∂μ.totalVariation < ∞ := lintegral_edist_lt_top_of_prod hμ.2 e
  have hμp : ∫⁻ x, edist x e ∂μ.toJordanDecomposition.posPart < ∞ :=
    (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hμtv
  have hμn : ∫⁻ x, edist x e ∂μ.toJordanDecomposition.negPart < ∞ :=
    (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hμtv
  by_cases hc : 0 ≤ c
  · have : IsFiniteMeasure (ENNReal.ofReal c • μ.toJordanDecomposition.posPart) := isFiniteMeasure_ofReal_smul c _
    have : IsFiniteMeasure (ENNReal.ofReal c • μ.toJordanDecomposition.negPart) := isFiniteMeasure_ofReal_smul c _
    have hEq : c • μ = (ENNReal.ofReal c • μ.toJordanDecomposition.posPart).toSignedMeasure -
        (ENNReal.ofReal c • μ.toJordanDecomposition.negPart).toSignedMeasure := by
      rw [toSignedMeasure_smul_real hc, toSignedMeasure_smul_real hc]
      ext E hE
      have hj := congrArg (fun s : SignedMeasure X => s E) (SignedMeasure.toSignedMeasure_toJordanDecomposition μ).symm
      change μ E = μ.toJordanDecomposition.posPart.toSignedMeasure E - μ.toJordanDecomposition.negPart.toSignedMeasure E at hj
      simp only [smul_apply, sub_apply, smul_eq_mul, hj]; ring
    have h1 : ∫⁻ x, edist x e ∂(ENNReal.ofReal c • μ.toJordanDecomposition.posPart) < ∞ := by
      rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμp
    have h2 : ∫⁻ x, edist x e ∂(ENNReal.ofReal c • μ.toJordanDecomposition.negPart) < ∞ := by
      rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμn
    rw [krIntegral_eq_sub_of_eq hEq h1 h2 hL, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hc, smul_eq_mul, smul_eq_mul]
    unfold krIntegral; ring
  · have hnc : 0 ≤ -c := by linarith
    have : IsFiniteMeasure (ENNReal.ofReal (-c) • μ.toJordanDecomposition.negPart) := isFiniteMeasure_ofReal_smul (-c) _
    have : IsFiniteMeasure (ENNReal.ofReal (-c) • μ.toJordanDecomposition.posPart) := isFiniteMeasure_ofReal_smul (-c) _
    have hEq : c • μ = (ENNReal.ofReal (-c) • μ.toJordanDecomposition.negPart).toSignedMeasure -
        (ENNReal.ofReal (-c) • μ.toJordanDecomposition.posPart).toSignedMeasure := by
      rw [toSignedMeasure_smul_real hnc, toSignedMeasure_smul_real hnc]
      ext E hE
      have hj := congrArg (fun s : SignedMeasure X => s E) (SignedMeasure.toSignedMeasure_toJordanDecomposition μ).symm
      change μ E = μ.toJordanDecomposition.posPart.toSignedMeasure E - μ.toJordanDecomposition.negPart.toSignedMeasure E at hj
      simp only [smul_apply, sub_apply, smul_eq_mul, hj]; ring
    have h1 : ∫⁻ x, edist x e ∂(ENNReal.ofReal (-c) • μ.toJordanDecomposition.negPart) < ∞ := by
      rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμn
    have h2 : ∫⁻ x, edist x e ∂(ENNReal.ofReal (-c) • μ.toJordanDecomposition.posPart) < ∞ := by
      rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμp
    rw [krIntegral_eq_sub_of_eq hEq h1 h2 hL, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hnc, smul_eq_mul, smul_eq_mul]
    unfold krIntegral; ring

/-! ### 3. Equality of probability measures from equal Lipschitz integrals -/

private lemma measure_eq_of_forall_lip_integral_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hEq : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂p = ∫ x, f x ∂q) :
    p = q := by
  have hclosed : ∀ F : Set X, IsClosed F → p F = q F := by
    intro F hF
    by_cases hFne : F.Nonempty
    · let fn : ℕ → X → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F)
      have hfn_lip : ∀ n : ℕ, LipschitzWith 1 (fun x => (1 / ((n : ℝ) + 1)) * fn n x) := fun n => by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        have hmax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
            simp [ha, hb, abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        have hmax : |fn n x - fn n y| ≤ ((n : ℝ) + 1) * |Metric.infDist x F - Metric.infDist y F| := by
          have h1 := hmax0 (1 - ((n : ℝ) + 1) * Metric.infDist x F) (1 - ((n : ℝ) + 1) * Metric.infDist y F)
          have h2 : 1 - ((n : ℝ) + 1) * Metric.infDist x F - (1 - ((n : ℝ) + 1) * Metric.infDist y F) =
              ((n : ℝ) + 1) * (Metric.infDist y F - Metric.infDist x F) := by ring
          rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_sub_comm (Metric.infDist y F)] at h1
          exact h1
        have hinf := (Metric.lipschitz_infDist_pt F).dist_le_mul x y
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hinf
        have hmul := mul_le_mul_of_nonneg_left (hmax.trans (mul_le_mul_of_nonneg_left hinf (by positivity)))
          (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
        calc 1 / ((n : ℝ) + 1) * |fn n x - fn n y|
            ≤ 1 / ((n : ℝ) + 1) * (((n : ℝ) + 1) * dist x y) := hmul
          _ = dist x y := by field_simp
      have hfn_int_eq : ∀ n, ∫ x, fn n x ∂p = ∫ x, fn n x ∂q := fun n => by
        have h1 := hEq _ (hfn_lip n)
        rw [integral_const_mul, integral_const_mul] at h1
        exact mul_left_cancel₀ (by positivity : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0) h1
      have hfn_tend : ∀ x : X, Tendsto (fun n => fn n x) atTop (𝓝 (Set.indicator F (fun _ => (1 : ℝ)) x)) := fun x => by
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          refine tendsto_const_nhds.congr fun n => ?_
          simp [fn, Metric.infDist_zero_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hpos : 0 < Metric.infDist x F := by
            have hne0 : Metric.infDist x F ≠ 0 := by
              intro h0
              have : x ∈ closure F := (Metric.mem_closure_iff_infDist_zero hFne).mpr h0
              rw [hF.closure_eq] at this; exact hx this
            exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x F := by
            have h1 : 1 / Metric.infDist x F < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
            exact ((div_lt_iff₀ hpos).mp h1).le
          exact max_eq_left (by linarith)
      have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
        measurable_const.max (measurable_const.sub (measurable_const.mul (Metric.lipschitz_infDist_pt F).continuous.measurable))
      have hfn_bnd : ∀ n x, ‖fn n x‖ ≤ (1 : ℝ) := fun n x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := F)])
      have hp_tend := tendsto_integral_of_dominated_convergence (μ := p) (fun _ => (1 : ℝ))
        (fun n => (hfn_meas n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hfn_bnd n)) (Eventually.of_forall hfn_tend)
      have hq_tend := tendsto_integral_of_dominated_convergence (μ := q) (fun _ => (1 : ℝ))
        (fun n => (hfn_meas n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hfn_bnd n)) (Eventually.of_forall hfn_tend)
      have hind_eq : ∫ x, Set.indicator F (fun _ => (1 : ℝ)) x ∂p = ∫ x, Set.indicator F (fun _ => (1 : ℝ)) x ∂q :=
        tendsto_nhds_unique hp_tend (by simpa only [← hfn_int_eq] using hq_tend)
      rw [integral_indicator hF.measurableSet, integral_indicator hF.measurableSet,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hind_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top p _) (measure_ne_top q _)).mp hind_eq
    · have hemp : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
      simp [hemp]
  have hopen : ∀ U : Set X, IsOpen U → p U = q U := fun U hU => by
    have hc := hclosed Uᶜ hU.isClosed_compl
    have hp1 : p U + p Uᶜ = 1 := by
      rw [measure_add_measure_compl hU.measurableSet, measure_univ]
    have hq1 : q U + q Uᶜ = 1 := by
      rw [measure_add_measure_compl hU.measurableSet, measure_univ]
    rw [hc] at hp1
    exact (ENNReal.add_left_inj (measure_ne_top q Uᶜ)).mp (hp1.trans hq1.symm)
  refine Measure.ext_of_generateFrom_of_iUnion {U : Set X | IsOpen U} (fun _ => Set.univ)
    BorelSpace.measurable_eq (fun U hU V hV _ => hU.inter hV) (Set.iUnion_const Set.univ)
    (fun _ => isOpen_univ) (fun _ => measure_ne_top p _) hopen

/-! ### 4. Finite measurable quantization for density -/

private lemma exists_finite_quantizer {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : μ ∈ Delta1 X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (T : X → X), Measurable T ∧ (∀ x, T x ∈ s) ∧
      ∫⁻ x, edist x (T x) ∂μ ≤ ENNReal.ofReal δ := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
  let B : ℕ → Set X := fun n => Metric.ball (d n) (δ / 2)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => Metric.isOpen_ball.measurableSet
  have hB_cover : (⋃ n : ℕ, B n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, B, Metric.mem_ball]
    exact Metric.denseRange_iff.mp hd_dense x (δ / 2) (half_pos hδ)
  let U : ℕ → Set X := fun N => ⋃ n < N, B n
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
    MeasurableSet.biUnion (Set.to_countable _) fun n _ => hB_meas n
  have hdist_int : Integrable (fun x => dist x (d 0)) μ :=
    integrable_of_lip_finite (lintegral_edist_lt_top_of_prod hμ.2 (d 0))
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa [Real.dist_eq] using abs_dist_sub_le x y (d 0))
  have htail_tend : Tendsto (fun N : ℕ => ∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => dist x (d 0)) ?_ hdist_int ?_ ?_
    · intro N; exact hdist_int.aestronglyMeasurable.indicator (hU_meas N).compl
    · intro N; refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ (U N)ᶜ
      · rw [Set.indicator_of_mem hx, abs_of_nonneg dist_nonneg]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact dist_nonneg
    · refine Eventually.of_forall fun x => ?_
      have hx_cov : x ∈ ⋃ n : ℕ, B n := by rw [hB_cover]; trivial
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx_cov
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
      have hxU : x ∈ U N := mem_iUnion₂.mpr ⟨n₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hN, hn₀⟩
      rw [Set.indicator_of_notMem (by simp [hxU])]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_tend) (δ / 2) (half_pos hδ)
  set N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let E : ℕ → Set X := fun n => B n \ ⋃ j < n, B j
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (hB_meas n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hB_meas j)
  let s : Finset X := (Finset.range N).image d
  let T : X → X := fun x => if h : ∃ n < N, x ∈ B n then d (Nat.find h) else d 0
  have hT_in_s : ∀ x, T x ∈ s := fun x => by
    dsimp only [T]; split_ifs with h
    · exact Finset.mem_image.mpr ⟨Nat.find h, Finset.mem_range.mpr (Nat.find_spec h).1, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN_pos, rfl⟩
  have hT_meas : Measurable T := by
    intro V _
    have hpre : T ⁻¹' V =
        (⋃ n ∈ (Finset.range N).filter (fun n => d n ∈ V), E n) ∪
        (if d 0 ∈ V then (U N)ᶜ else ∅) := by
      ext x
      by_cases hx : ∃ n < N, x ∈ B n
      · have hxU : x ∈ U N := by rcases hx with ⟨n, hn, hxn⟩; exact mem_iUnion₂.mpr ⟨n, hn, hxn⟩
        have hnotC : x ∉ (U N)ᶜ := by simp [hxU]
        set k := Nat.find hx
        have hk_lt : k < N := (Nat.find_spec hx).1
        have hk_mem : x ∈ B k := (Nat.find_spec hx).2
        have hk_E : x ∈ E k := ⟨hk_mem, by
          intro hprev; obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hprev
          exact Nat.find_min hx hjlt ⟨hjlt.trans hk_lt, hxj⟩⟩
        have hTx : T x = d k := by simp [T, hx, k]
        simp only [mem_preimage, hTx, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
        constructor
        · intro hdk; left; exact ⟨k, ⟨hk_lt, hdk⟩, hk_E⟩
        · rintro (⟨n, ⟨hn, hdn⟩, hnE⟩ | hr)
          · have hnk : n = k := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Nat.find_min hx hlt ⟨hn, hnE.1⟩
              · exact hnE.2 (mem_iUnion₂.mpr ⟨k, hgt, hk_mem⟩)
            rwa [← hnk]
          · split_ifs at hr with h0
            · exact False.elim (hnotC hr)
            · exact False.elim hr
      · have hxU : x ∈ (U N)ᶜ := by intro hx'; obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx'; exact hx ⟨n, hn, hxn⟩
        have hTx : T x = d 0 := by simp [T, hx]
        simp only [mem_preimage, hTx, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
        constructor
        · intro hd0; right; simp [hd0, hxU]
        · rintro (⟨n, ⟨hn, _⟩, hnE⟩ | hr)
          · exact False.elim (hx ⟨n, hn, hnE.1⟩)
          · split_ifs at hr with h0
            · exact h0
            · exact False.elim hr
    rw [hpre]
    refine (Finset.measurableSet_biUnion _ fun n _ => hE_meas n).union ?_
    split_ifs
    · exact (hU_meas N).compl
    · exact MeasurableSet.empty
  have hT_bound : ∀ x, edist x (T x) ≤ ENNReal.ofReal (δ / 2) + Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x := fun x => by
    by_cases hx : ∃ n < N, x ∈ B n
    · have hTx : T x = d (Nat.find hx) := by simp [T, hx]
      rw [hTx, edist_dist]
      exact (ENNReal.ofReal_le_ofReal (Nat.find_spec hx).2.le).trans le_self_add
    · have hxU : x ∈ (U N)ᶜ := by intro hx'; obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx'; exact hx ⟨n, hn, hxn⟩
      have hTx : T x = d 0 := by simp [T, hx]
      rw [hTx, Set.indicator_of_mem hxU]; exact le_add_self
  have htail_lint : ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ ≤ ENNReal.ofReal (δ / 2) := by
    have h1 := hN₀ N hN_ge; rw [Real.dist_eq, sub_zero] at h1
    have hnn : 0 ≤ ∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ :=
      integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => dist_nonneg) x
    rw [abs_of_nonneg hnn] at h1
    have hint_ind : Integrable (Set.indicator (U N)ᶜ (fun x => dist x (d 0))) μ := hdist_int.indicator (hU_meas N).compl
    have heq : ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ =
        ENNReal.ofReal (∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ind
            (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => dist_nonneg) x)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ (U N)ᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, edist_dist]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [heq]; exact ENNReal.ofReal_le_ofReal h1.le
  refine ⟨s, T, hT_meas, hT_in_s, ?_⟩
  have hm_ind : Measurable (Set.indicator (U N)ᶜ (fun x => edist x (d 0))) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.indicator (hU_meas N).compl
  calc ∫⁻ x, edist x (T x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (δ / 2) + Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x) ∂μ := lintegral_mono hT_bound
    _ = ENNReal.ofReal (δ / 2) + ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ := by
        rw [lintegral_add_right _ hm_ind, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add le_rfl htail_lint
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

end LipBernoulliProp22

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    KR X = {σ | ∃ α : ℝ, 0 ≤ α ∧ ∃ p ∈ Delta1 X, ∃ q ∈ Delta1 X, σ = α • diff p q} ∧
    (∀ α : ℝ, 0 ≤ α → ∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X,
      krNorm (α • diff p q) = ENNReal.ofReal α * W1 p q) ∧
    (∀ μ ∈ KR X, krNorm μ < ∞) ∧
    (∀ μ ∈ KR X, krNorm μ = 0 → μ = 0) ∧
    (∀ μ ∈ KR X, ∀ ν ∈ KR X, krNorm (μ + ν) ≤ krNorm μ + krNorm ν) ∧
    (∀ c : ℝ, ∀ μ ∈ KR X, krNorm (c • μ) = ENNReal.ofReal |c| * krNorm μ) ∧
    (∀ μ ∈ KR X, ∀ ε : ℝ, 0 < ε →
      ∃ μ₀ ∈ KR X, IsFinitelySupported μ₀ ∧ krNorm (μ - μ₀) ≤ ENNReal.ofReal ε) := by
  have hKR_eq : KR X = {σ | ∃ α : ℝ, 0 ≤ α ∧ ∃ p ∈ Delta1 X, ∃ q ∈ Delta1 X, σ = α • diff p q} := by
    ext σ; constructor
    · intro hσ
      set μp := σ.toJordanDecomposition.posPart
      set μn := σ.toJordanDecomposition.negPart
      have hσ_decomp : σ = μp.toSignedMeasure - μn.toSignedMeasure :=
        (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
      have huniv_eq : μp Set.univ = μn Set.univ := by
        have h0 : σ Set.univ = 0 := hσ.1
        rw [hσ_decomp] at h0
        change μp.toSignedMeasure Set.univ - μn.toSignedMeasure Set.univ = 0 at h0
        simp only [Measure.toSignedMeasure_apply, if_pos MeasurableSet.univ] at h0
        have hreal : μp.real Set.univ = μn.real Set.univ := by linarith
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
      set α : ℝ := μp.real Set.univ
      have hα_nn : 0 ≤ α := ENNReal.toReal_nonneg
      by_cases hα0 : α = 0
      · obtain ⟨x₀⟩ := ‹Nonempty X›
        have hμp0 : μp = 0 := Measure.measure_univ_eq_zero.mp
          ((ENNReal.toReal_eq_zero_iff _).mp hα0 |>.resolve_right (measure_ne_top _ _))
        have hμn0 : μn = 0 := Measure.measure_univ_eq_zero.mp (huniv_eq ▸ Measure.measure_univ_eq_zero.mpr hμp0)
        have hσ0 : σ = 0 := by
          ext E hE; rw [hσ_decomp]
          change μp.toSignedMeasure E - μn.toSignedMeasure E = 0
          simp [hμp0, hμn0]
        have hdirac : Measure.dirac x₀ ∈ Delta1 X := ⟨inferInstance, by
          have : ∫⁻ z, edist z.1 z.2 ∂((Measure.dirac x₀).prod (Measure.dirac x₀)) = 0 := by
            rw [Measure.dirac_prod_dirac, lintegral_dirac]; simp
          rw [this]; exact ENNReal.zero_lt_top⟩
        exact ⟨0, le_rfl, Measure.dirac x₀, hdirac, Measure.dirac x₀, hdirac, by simp [hσ0]⟩
      · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
        let p : Measure X := ENNReal.ofReal α⁻¹ • μp
        let q : Measure X := ENNReal.ofReal α⁻¹ • μn
        have hμp_eq : μp Set.univ = ENNReal.ofReal α := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        have hp_prob : IsProbabilityMeasure p := ⟨by
          simp only [p, Measure.smul_apply, smul_eq_mul, hμp_eq]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le), inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]⟩
        have hq_prob : IsProbabilityMeasure q := ⟨by
          simp only [q, Measure.smul_apply, smul_eq_mul, ← huniv_eq, hμp_eq]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le), inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]⟩
        obtain ⟨e⟩ := ‹Nonempty X›
        have htv_ed : ∫⁻ x, edist x e ∂σ.totalVariation < ∞ :=
          LipBernoulliProp22.lintegral_edist_lt_top_of_prod hσ.2 e
        have hp_ed : ∫⁻ x, edist x e ∂p < ∞ := by
          dsimp only [p]; rw [lintegral_smul_measure]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt htv_ed)
        have hq_ed : ∫⁻ x, edist x e ∂q < ∞ := by
          dsimp only [q]; rw [lintegral_smul_measure]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt htv_ed)
        have hpD : p ∈ Delta1 X := ⟨hp_prob, LipBernoulliProp22.prod_lt_top_of_lintegral_edist e hp_ed⟩
        have hqD : q ∈ Delta1 X := ⟨hq_prob, LipBernoulliProp22.prod_lt_top_of_lintegral_edist e hq_ed⟩
        have : IsFiniteMeasure (ENNReal.ofReal α • p) := LipBernoulliProp22.isFiniteMeasure_ofReal_smul α p
        have : IsFiniteMeasure (ENNReal.ofReal α • q) := LipBernoulliProp22.isFiniteMeasure_ofReal_smul α q
        refine ⟨α, hα_pos.le, p, hpD, q, hqD, ?_⟩
        rw [hσ_decomp, diff, LipBernoulliProp22.toSM_eq, LipBernoulliProp22.toSM_eq, smul_sub,
            ← LipBernoulliProp22.toSignedMeasure_smul_real hα_pos.le p,
            ← LipBernoulliProp22.toSignedMeasure_smul_real hα_pos.le q]
        have hp_back : ENNReal.ofReal α • p = μp := by
          dsimp only [p]; rw [smul_smul, ← ENNReal.ofReal_mul hα_pos.le, mul_inv_cancel₀ hα_pos.ne',
            ENNReal.ofReal_one, one_smul]
        have hq_back : ENNReal.ofReal α • q = μn := by
          dsimp only [q]; rw [smul_smul, ← ENNReal.ofReal_mul hα_pos.le, mul_inv_cancel₀ hα_pos.ne',
            ENNReal.ofReal_one, one_smul]
        ext E hE
        simp only [sub_apply, Measure.toSignedMeasure_apply, if_pos hE, Measure.real, hp_back, hq_back]
    · rintro ⟨α, hα, p, hp, q, hq, rfl⟩
      have : IsProbabilityMeasure p := hp.1
      have : IsProbabilityMeasure q := hq.1
      refine ⟨?_, ?_⟩
      · simp [diff, LipBernoulliProp22.toSM_eq, Measure.toSignedMeasure_apply, Measure.real]
      · obtain ⟨e⟩ := ‹Nonempty X›
        have htv_le : (α • diff p q).totalVariation ≤ ENNReal.ofReal α • (p + q) := by
          rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
              ← SignedMeasure.totalVariation_eq_variation]
          have hnn : (‖α‖₊ : ℝ≥0∞) = ENNReal.ofReal α := by
            rw [Real.nnnorm_of_nonneg hα, ENNReal.ofReal_eq_coe_nnreal hα]
          rw [← Measure.coe_nnreal_smul, hnn]
          exact Measure.le_iff'.mpr fun E => mul_le_mul_of_nonneg_left
            (Measure.le_iff'.mp (LipBernoulliProp22.totalVariation_diff_le p q) E) zero_le
        have hed : ∫⁻ x, edist x e ∂(α • diff p q).totalVariation < ∞ := by
          have hed_pq : ∫⁻ x, edist x e ∂(ENNReal.ofReal α • (p + q)) < ∞ := by
            rw [lintegral_smul_measure, lintegral_add_measure]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
              ⟨LipBernoulliProp22.lintegral_edist_lt_top_of_prod hp.2 e,
               LipBernoulliProp22.lintegral_edist_lt_top_of_prod hq.2 e⟩)
          exact (lintegral_mono' htv_le le_rfl).trans_lt hed_pq
        exact LipBernoulliProp22.prod_lt_top_of_lintegral_edist e hed
  have hnorm_smul_diff : ∀ α : ℝ, 0 ≤ α → ∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X,
      krNorm (α • diff p q) = ENNReal.ofReal α * W1 p q := by
    intro α hα p hp q hq
    rw [eq_4_kantorovich_rubinstein p q hp hq]
    unfold krNorm
    by_cases hα0 : α = 0
    · subst hα0
      simp only [zero_smul, ENNReal.ofReal_zero, zero_mul]
      refine le_antisymm (iSup₂_le fun f hf => ?_) zero_le
      have h0 : krIntegral (0 : SignedMeasure X) f = 0 := by
        simpa [zero_mul] using LipBernoulliProp22.krIntegral_smul_diff le_rfl hp hq hf
      simp [h0]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun f hf => ?_
        rw [LipBernoulliProp22.krIntegral_smul_diff hα hp hq hf, abs_mul, abs_of_nonneg hα,
            ENNReal.ofReal_mul hα]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) =>
            ENNReal.ofReal |∫ x, g x ∂p - ∫ x, g x ∂q|) f hf) zero_le
      · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hα_ne0) (Or.inl ENNReal.ofReal_ne_top)]
        refine iSup₂_le fun f hf => ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hα_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        have hle := le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) =>
          ENNReal.ofReal |krIntegral (α • diff p q) g|) f hf
        rwa [LipBernoulliProp22.krIntegral_smul_diff hα hp hq hf, abs_mul, abs_of_nonneg hα,
            ENNReal.ofReal_mul hα] at hle
  have hw1_lt_top : ∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X, W1 p q < ∞ := fun p hp q hq => by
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
        ⟨ENNReal.mul_lt_top (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hp.2 e) (measure_lt_top q _),
         ENNReal.mul_lt_top (measure_lt_top p _) (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hq.2 e)⟩)
    exact (iInf₂_le (p.prod q) ⟨inferInstance, Measure.map_fst_prod.trans (by simp), Measure.map_snd_prod.trans (by simp)⟩).trans_lt hprod_fin
  refine ⟨hKR_eq, hnorm_smul_diff, ?_, ?_, ?_, ?_, ?_⟩
  · -- Finite norm on `KR X`
    intro μ hμ
    rw [hKR_eq] at hμ
    obtain ⟨α, hα, p, hp, q, hq, rfl⟩ := hμ
    rw [hnorm_smul_diff α hα p hp q hq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw1_lt_top p hp q hq)
  · -- Definiteness
    intro μ hμ h0
    rw [hKR_eq] at hμ
    obtain ⟨α, hα, p, hp, q, hq, rfl⟩ := hμ
    by_cases hα0 : α = 0
    · simp [hα0]
    have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have : IsProbabilityMeasure p := hp.1
    have : IsProbabilityMeasure q := hq.1
    have hpq : p = q := by
      refine LipBernoulliProp22.measure_eq_of_forall_lip_integral_eq fun f hf => ?_
      have hle : ENNReal.ofReal |krIntegral (α • diff p q) f| ≤ 0 := by
        rw [← h0]; exact le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) =>
          ENNReal.ofReal |krIntegral (α • diff p q) g|) f hf
      have habs0 : |krIntegral (α • diff p q) f| = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le)) (abs_nonneg _)
      rw [LipBernoulliProp22.krIntegral_smul_diff hα hp hq hf, abs_mul, abs_of_pos hα_pos] at habs0
      have hsub0 : |∫ x, f x ∂p - ∫ x, f x ∂q| = 0 := (mul_eq_zero.mp habs0).resolve_left hα_pos.ne'
      linarith [abs_eq_zero.mp hsub0]
    simp [hpq, diff]
  · -- Subadditivity
    intro μ hμ ν hν
    unfold krNorm
    refine iSup₂_le fun f hf => ?_
    rw [LipBernoulliProp22.krIntegral_add hμ hν hf]
    calc ENNReal.ofReal |krIntegral μ f + krIntegral ν f|
        ≤ ENNReal.ofReal (|krIntegral μ f| + |krIntegral ν f|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |krIntegral μ f| + ENNReal.ofReal |krIntegral ν f| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal |krIntegral μ g|) +
          (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal |krIntegral ν g|) :=
          add_le_add
            (le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal |krIntegral μ g|) f hf)
            (le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal |krIntegral ν g|) f hf)
  · -- Absolute homogeneity
    intro c μ hμ
    unfold krNorm
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul]
      refine le_antisymm (iSup₂_le fun f hf => ?_) zero_le
      have h0 : krIntegral (0 : SignedMeasure X) f = 0 := by
        simpa [zero_mul] using LipBernoulliProp22.krIntegral_smul 0 hμ hf
      simp [h0]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc0
      have hc_ne0 : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun f hf => ?_
        rw [LipBernoulliProp22.krIntegral_smul c hμ hf, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal |krIntegral μ g|) f hf) zero_le
      · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top)]
        refine iSup₂_le fun f hf => ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        have hle := le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) =>
          ENNReal.ofReal |krIntegral (c • μ) g|) f hf
        rwa [LipBernoulliProp22.krIntegral_smul c hμ hf, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)] at hle
  · -- Density of finitely supported measures in `KR X`
    intro μ hμ ε hε
    have hμ' := hμ
    rw [hKR_eq] at hμ'
    obtain ⟨α, hα, p, hp, q, hq, rfl⟩ := hμ'
    by_cases hα0 : α = 0
    · subst hα0
      refine ⟨0, ?_, ⟨∅, fun _ => 0, by simp⟩, ?_⟩
      · rw [hKR_eq]; exact ⟨0, le_rfl, p, hp, q, hq, by simp⟩
      · simp only [zero_smul, sub_self]
        unfold krNorm
        refine iSup₂_le fun f hf => ?_
        have h0 : krIntegral (0 : SignedMeasure X) f = 0 := by
          simpa [zero_mul] using LipBernoulliProp22.krIntegral_smul_diff le_rfl hp hq hf
        simp [h0]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have : IsProbabilityMeasure p := hp.1
      have : IsProbabilityMeasure q := hq.1
      set δ : ℝ := ε / (2 * α)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨s, T, hT_m, hT_s, hT_err⟩ := LipBernoulliProp22.exists_finite_quantizer hp hδ
      obtain ⟨s', T', hT'_m, hT'_s, hT'_err⟩ := LipBernoulliProp22.exists_finite_quantizer hq hδ
      let p₀ : Measure X := p.map T
      let q₀ : Measure X := q.map T'
      have hp₀_prob : IsProbabilityMeasure p₀ := Measure.isProbabilityMeasure_map hT_m.aemeasurable
      have hq₀_prob : IsProbabilityMeasure q₀ := Measure.isProbabilityMeasure_map hT'_m.aemeasurable
      classical
      have hp₀_eq : p₀ = ∑ x ∈ s, p (T ⁻¹' {x}) • Measure.dirac x := by
        ext E hE
        rw [Measure.map_apply hT_m hE]
        simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
        have hdisj : Set.PairwiseDisjoint (s : Set X) (fun x => T ⁻¹' E ∩ T ⁻¹' {x}) :=
          fun a _ b _ hab => disjoint_left.mpr fun z hza hzb => hab (hza.2.symm.trans hzb.2)
        have hunion : T ⁻¹' E = ⋃ x ∈ s, (T ⁻¹' E ∩ T ⁻¹' {x}) := by
          ext z; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
          exact ⟨fun hz => ⟨T z, hT_s z, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
        rw [hunion, measure_biUnion_finset hdisj fun x _ => (hT_m hE).inter (hT_m (measurableSet_singleton x))]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxE : x ∈ E
        · have hinter : T ⁻¹' E ∩ T ⁻¹' {x} = T ⁻¹' {x} := by
            ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
            exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hxE, h⟩⟩
          rw [hinter, Set.indicator_of_mem hxE, Pi.one_apply, mul_one]
        · have hinter : T ⁻¹' E ∩ T ⁻¹' {x} = ∅ := by
            ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hzE, hzx⟩; exact hxE (hzx ▸ hzE)
          rw [hinter, measure_empty, Set.indicator_of_notMem hxE, mul_zero]
      have hq₀_eq : q₀ = ∑ y ∈ s', q (T' ⁻¹' {y}) • Measure.dirac y := by
        ext E hE
        rw [Measure.map_apply hT'_m hE]
        simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
        have hdisj : Set.PairwiseDisjoint (s' : Set X) (fun y => T' ⁻¹' E ∩ T' ⁻¹' {y}) :=
          fun a _ b _ hab => disjoint_left.mpr fun z hza hzb => hab (hza.2.symm.trans hzb.2)
        have hunion : T' ⁻¹' E = ⋃ y ∈ s', (T' ⁻¹' E ∩ T' ⁻¹' {y}) := by
          ext z; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
          exact ⟨fun hz => ⟨T' z, hT'_s z, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
        rw [hunion, measure_biUnion_finset hdisj fun y _ => (hT'_m hE).inter (hT'_m (measurableSet_singleton y))]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyE : y ∈ E
        · have hinter : T' ⁻¹' E ∩ T' ⁻¹' {y} = T' ⁻¹' {y} := by
            ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
            exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hyE, h⟩⟩
          rw [hinter, Set.indicator_of_mem hyE, Pi.one_apply, mul_one]
        · have hinter : T' ⁻¹' E ∩ T' ⁻¹' {y} = ∅ := by
            ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hzE, hzy⟩; exact hyE (hzy ▸ hzE)
          rw [hinter, measure_empty, Set.indicator_of_notMem hyE, mul_zero]
      obtain ⟨e⟩ := ‹Nonempty X›
      have hp₀_D : p₀ ∈ Delta1 X := ⟨hp₀_prob, LipBernoulliProp22.prod_lt_top_of_lintegral_edist e (by
        rw [hp₀_eq, lintegral_finsetSum_measure]
        exact ENNReal.sum_lt_top.mpr fun x _ => by
          rw [lintegral_smul_measure, lintegral_dirac]
          exact ENNReal.mul_lt_top (measure_lt_top p _) (edist_lt_top x e))⟩
      have hq₀_D : q₀ ∈ Delta1 X := ⟨hq₀_prob, LipBernoulliProp22.prod_lt_top_of_lintegral_edist e (by
        rw [hq₀_eq, lintegral_finsetSum_measure]
        exact ENNReal.sum_lt_top.mpr fun y _ => by
          rw [lintegral_smul_measure, lintegral_dirac]
          exact ENNReal.mul_lt_top (measure_lt_top q _) (edist_lt_top y e))⟩
      let μ₀ : SignedMeasure X := α • diff p₀ q₀
      have hμ₀_KR : μ₀ ∈ KR X := by rw [hKR_eq]; exact ⟨α, hα, p₀, hp₀_D, q₀, hq₀_D, rfl⟩
      have hμ₀_fs : IsFinitelySupported μ₀ := by
        refine ⟨s ∪ s', fun x => (if x ∈ s then α * p.real (T ⁻¹' {x}) else 0) -
          (if x ∈ s' then α * q.real (T' ⁻¹' {x}) else 0), ?_⟩
        ext E hE
        simp only [μ₀, diff, LipBernoulliProp22.toSM_eq, smul_apply, sub_apply,
          Measure.toSignedMeasure_apply, if_pos hE, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
        have hp_eval : p₀.real E = ∑ x ∈ s, p.real (T ⁻¹' {x}) * (Measure.dirac x).real E := by
          rw [hp₀_eq]; simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
          rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top p _) (measure_ne_top _ _)]
          refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
        have hq_eval : q₀.real E = ∑ y ∈ s', q.real (T' ⁻¹' {y}) * (Measure.dirac y).real E := by
          rw [hq₀_eq]; simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
          rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top q _) (measure_ne_top _ _)]
          refine Finset.sum_congr rfl fun y _ => ENNReal.toReal_mul
        rw [hp_eval, hq_eval, mul_sub, Finset.mul_sum, Finset.mul_sum]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left (fun x _ hx => by simp [hx])]
          refine Finset.sum_congr rfl fun x hx => by simp [hx, mul_assoc]
        · rw [← Finset.sum_subset Finset.subset_union_right (fun y _ hy => by simp [hy])]
          refine Finset.sum_congr rfl fun y hy => by simp [hy, mul_assoc]
      refine ⟨μ₀, hμ₀_KR, hμ₀_fs, ?_⟩
      -- Bound `krNorm (α • diff p q - α • diff p₀ q₀) ≤ ENNReal.ofReal ε`
      unfold krNorm
      refine iSup₂_le fun f hf => ?_
      have hneg_μ₀ : -μ₀ ∈ KR X := by
        rw [hKR_eq]; refine ⟨α, hα, q₀, hq₀_D, p₀, hp₀_D, ?_⟩
        ext E hE; simp only [μ₀, diff, neg_apply, smul_apply, sub_apply, smul_eq_mul]; ring
      have hsub_eq : krIntegral (α • diff p q - μ₀) f =
          α * ((∫ x, f x ∂p - ∫ x, f x ∂p₀) - (∫ y, f y ∂q - ∫ y, f y ∂q₀)) := by
        rw [sub_eq_add_neg, LipBernoulliProp22.krIntegral_add hμ hneg_μ₀ hf]
        have hneg_val : krIntegral (-μ₀) f = -krIntegral μ₀ f := by
          have hneg_eq : (-1 : ℝ) • μ₀ = -μ₀ := by
            ext E hE; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
          have h1 := LipBernoulliProp22.krIntegral_smul (-1 : ℝ) hμ₀_KR hf
          rw [hneg_eq, neg_one_mul] at h1; exact h1
        rw [hneg_val, LipBernoulliProp22.krIntegral_smul_diff hα hp hq hf,
            LipBernoulliProp22.krIntegral_smul_diff hα hp₀_D hq₀_D hf]; ring
      rw [hsub_eq, abs_mul, abs_of_pos hα_pos, ENNReal.ofReal_mul hα]
      have hp_gap : ENNReal.ofReal |∫ x, f x ∂p - ∫ x, f x ∂p₀| ≤ ENNReal.ofReal δ := by
        have hp₀_int : ∫ x, f x ∂p₀ = ∫ x, f (T x) ∂p :=
          integral_map hT_m.aemeasurable hf.continuous.measurable.aestronglyMeasurable
        have hf_int_p := LipBernoulliProp22.integrable_of_lip_finite
          (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hp.2 e) hf
        have hfT_int_p : Integrable (fun x => f (T x)) p :=
          (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable hT_m.aemeasurable).mp
            (LipBernoulliProp22.integrable_of_lip_finite (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hp₀_D.2 e) hf)
        rw [hp₀_int, ← integral_sub hf_int_p hfT_int_p, ← Real.enorm_eq_ofReal_abs]
        calc ‖∫ x, (f x - f (T x)) ∂p‖ₑ
            ≤ ∫⁻ x, ‖f x - f (T x)‖ₑ ∂p := enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ x, edist x (T x) ∂p := lintegral_mono fun x => by
              rw [Real.enorm_eq_ofReal_abs, edist_dist]
              exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hf.dist_le_mul x (T x))
          _ ≤ ENNReal.ofReal δ := hT_err
      have hq_gap : ENNReal.ofReal |∫ y, f y ∂q - ∫ y, f y ∂q₀| ≤ ENNReal.ofReal δ := by
        have hq₀_int : ∫ y, f y ∂q₀ = ∫ y, f (T' y) ∂q :=
          integral_map hT'_m.aemeasurable hf.continuous.measurable.aestronglyMeasurable
        have hf_int_q := LipBernoulliProp22.integrable_of_lip_finite
          (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hq.2 e) hf
        have hfT'_int_q : Integrable (fun y => f (T' y)) q :=
          (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable hT'_m.aemeasurable).mp
            (LipBernoulliProp22.integrable_of_lip_finite (LipBernoulliProp22.lintegral_edist_lt_top_of_prod hq₀_D.2 e) hf)
        rw [hq₀_int, ← integral_sub hf_int_q hfT'_int_q, ← Real.enorm_eq_ofReal_abs]
        calc ‖∫ y, (f y - f (T' y)) ∂q‖ₑ
            ≤ ∫⁻ y, ‖f y - f (T' y)‖ₑ ∂q := enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ y, edist y (T' y) ∂q := lintegral_mono fun y => by
              rw [Real.enorm_eq_ofReal_abs, edist_dist]
              exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hf.dist_le_mul y (T' y))
          _ ≤ ENNReal.ofReal δ := hT'_err
      calc ENNReal.ofReal α * ENNReal.ofReal |(∫ x, f x ∂p - ∫ x, f x ∂p₀) - (∫ y, f y ∂q - ∫ y, f y ∂q₀)|
          ≤ ENNReal.ofReal α * (ENNReal.ofReal |∫ x, f x ∂p - ∫ x, f x ∂p₀| + ENNReal.ofReal |∫ y, f y ∂q - ∫ y, f y ∂q₀|) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
        _ ≤ ENNReal.ofReal α * (ENNReal.ofReal δ + ENNReal.ofReal δ) :=
            mul_le_mul_of_nonneg_left (add_le_add hp_gap hq_gap) zero_le
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_mul hα]
            congr 1; dsimp only [δ]; field_simp [hα_pos.ne']; ring
