-- Prove2me | solution 1 for LipBernoulli.MultiUtility.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:51:02.740729+00:00
-- url     : https://prove2.me/submissions/7ea7f717-4755-45b7-a4b2-b8f0bfa6a58d

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting
import Definitions.hex_23.hex_d0.Def_LipBernoulli_MultiUtility_KR
import Theorems.hex_50.hex_da.Thm_LipBernoulli_MultiUtility_proposition_2_2
import Theorems.hex_bb.hex_21.Thm_LipBernoulli_MultiUtility_proposition_4_2
import Theorems.hex_e9.hex_55.Thm_LipBernoulli_MultiUtility_lemma_4_5

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace LipBernoulliThm46

open LipBernoulli.MultiUtility

/-! ### 1. Basic helpers for `Delta1`, `dirac`, and `krIntegral` -/

private lemma dirac_mem_delta1 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : X) : Measure.dirac x ∈ Delta1 X := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_prod_dirac, lintegral_dirac]; simp

private lemma w1_dirac_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x y : X) : W1 (Measure.dirac x) (Measure.dirac y) ≤ edist x y := by
  unfold W1 RWPI.SqrtLasso.transportCost
  have hfst : (Measure.dirac (x, y)).map Prod.fst = Measure.dirac x := by
    ext E hE; rw [Measure.map_apply measurable_fst hE, Measure.dirac_apply' _ (measurable_fst hE),
      Measure.dirac_apply' _ hE]; rfl
  have hsnd : (Measure.dirac (x, y)).map Prod.snd = Measure.dirac y := by
    ext E hE; rw [Measure.map_apply measurable_snd hE, Measure.dirac_apply' _ (measurable_snd hE),
      Measure.dirac_apply' _ hE]; rfl
  calc ⨅ (π : Measure (X × X)) (_ : IsProbabilityMeasure π ∧ π.map Prod.fst = Measure.dirac x ∧
        π.map Prod.snd = Measure.dirac y), ∫⁻ w, edist w.1 w.2 ∂π
      ≤ ∫⁻ w, edist w.1 w.2 ∂(Measure.dirac (x, y)) :=
        iInf₂_le (Measure.dirac (x, y)) ⟨inferInstance, hfst, hsnd⟩
    _ = edist x y := by rw [lintegral_dirac]

private lemma toSM_eq {X : Type*} [MeasurableSpace X] (p : Measure X) [hp : IsFiniteMeasure p] :
    toSM p = p.toSignedMeasure := by
  unfold toSM; exact dif_pos hp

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
      change μ.toSignedMeasure (E ∩ A) = j.posPart.toSignedMeasure (E ∩ A) - j.negPart.toSignedMeasure (E ∩ A) at hval
      simp only [Measure.toSignedMeasure_apply, if_pos (hE.inter hA_m)] at hval
      have hposR : j.posPart.real (E ∩ A) = 0 := by simp [Measure.real, hposA]
      have hμR : 0 ≤ μ.real (E ∩ A) := ENNReal.toReal_nonneg
      have hnegR : j.negPart.real (E ∩ A) = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp hnegR |>.resolve_right (measure_ne_top _ _)
    have hsplit : E = (E ∩ A) ∪ (E ∩ Aᶜ) := by ext x; by_cases hx : x ∈ A <;> simp
    rw [hsplit, measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
      (hE.inter hA_m.compl), h1, h2, add_zero]; rfl
  have hpos_eq : j.posPart = μ := by
    ext E hE
    have hval : μ.toSignedMeasure E = j.toSignedMeasure E := by rw [hj_eq]
    change μ.toSignedMeasure E = j.posPart.toSignedMeasure E - j.negPart.toSignedMeasure E at hval
    simp only [Measure.toSignedMeasure_apply, if_pos hE] at hval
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
  have hsum_int : ∫ x, f x ∂(μp + ν₂) = ∫ x, f x ∂(μn + ν₁) := by rw [hmeas_eq]
  rw [integral_add_measure (integrable_of_lip_finite hed_p hL) (integrable_of_lip_finite h2 hL),
      integral_add_measure (integrable_of_lip_finite hed_n hL) (integrable_of_lip_finite h1 hL)] at hsum_int
  unfold krIntegral; linarith

private lemma krIntegral_add {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : SignedMeasure X} (hμ : μ ∈ KR X) (hν : ν ∈ KR X)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral (μ + ν) f = krIntegral μ f + krIntegral ν f := by
  obtain ⟨e⟩ := ‹Nonempty X›
  have hμtv := lintegral_edist_lt_top_of_prod hμ.2 e
  have hνtv := lintegral_edist_lt_top_of_prod hν.2 e
  have hμp := (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hμtv
  have hμn := (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hμtv
  have hνp := (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hνtv
  have hνn := (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hνtv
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
  have hμtv := lintegral_edist_lt_top_of_prod hμ.2 e
  have hμp := (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl).trans_lt hμtv
  have hμn := (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt hμtv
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

private lemma krIntegral_diff {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X)
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    krIntegral (diff p q) f = ∫ x, f x ∂p - ∫ x, f x ∂q := by
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  obtain ⟨e⟩ := ‹Nonempty X›
  have hEq : diff p q = p.toSignedMeasure - q.toSignedMeasure := by
    rw [diff, toSM_eq, toSM_eq]
  exact krIntegral_eq_sub_of_eq hEq (lintegral_edist_lt_top_of_prod hp.2 e)
    (lintegral_edist_lt_top_of_prod hq.2 e) hL

/-! ### 2. Normed space structure on `KRV X` -/

@[ext]
private structure KRV (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  val : SignedMeasure X
  mem : val ∈ KR X

private lemma kr_zero_mem {X : Type*} [MetricSpace X] [MeasurableSpace X] : (0 : SignedMeasure X) ∈ KR X :=
  ⟨rfl, by rw [SignedMeasure.totalVariation_zero]; simp⟩

private lemma kr_add_mem {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : SignedMeasure X} (hμ : μ ∈ KR X) (hν : ν ∈ KR X) : μ + ν ∈ KR X := by
  refine ⟨by simp [hμ.1, hν.1], ?_⟩
  obtain ⟨e⟩ := ‹Nonempty X›
  have hle : (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
    simp only [SignedMeasure.totalVariation_eq_variation]; exact VectorMeasure.variation_add_le
  have hed : ∫⁻ x, edist x e ∂(μ + ν).totalVariation < ∞ := by
    have hsum : ∫⁻ x, edist x e ∂(μ.totalVariation + ν.totalVariation) < ∞ := by
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr
        ⟨lintegral_edist_lt_top_of_prod hμ.2 e, lintegral_edist_lt_top_of_prod hν.2 e⟩
    exact (lintegral_mono' hle le_rfl).trans_lt hsum
  exact prod_lt_top_of_lintegral_edist e hed

private lemma kr_smul_mem {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (c : ℝ) {μ : SignedMeasure X} (hμ : μ ∈ KR X) : c • μ ∈ KR X := by
  refine ⟨by simp [hμ.1], ?_⟩
  obtain ⟨e⟩ := ‹Nonempty X›
  have htv : (c • μ).totalVariation = (‖c‖₊ : ℝ≥0∞) • μ.totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
        ← SignedMeasure.totalVariation_eq_variation, Measure.coe_nnreal_smul]
  have hed : ∫⁻ x, edist x e ∂(c • μ).totalVariation < ∞ := by
    rw [htv, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_edist_lt_top_of_prod hμ.2 e)
  exact prod_lt_top_of_lintegral_edist e hed

private lemma kr_neg_mem {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ : SignedMeasure X} (hμ : μ ∈ KR X) : -μ ∈ KR X := by
  have h : (-1 : ℝ) • μ = -μ := by ext E hE; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
  rw [← h]; exact kr_smul_mem (-1) hμ

private lemma kr_sub_mem {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : SignedMeasure X} (hμ : μ ∈ KR X) (hν : ν ∈ KR X) : μ - ν ∈ KR X := by
  rw [sub_eq_add_neg]; exact kr_add_mem hμ (kr_neg_mem hν)

private lemma kr_diff_mem {X : Type*} [MetricSpace X] [Nonempty X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X) :
    diff p q ∈ KR X := by
  rw [(proposition_2_2 (X := X)).1]
  exact ⟨1, zero_le_one, p, hp, q, hq, by simp⟩

section KRVInstances

variable {X : Type*} [MetricSpace X] [Nonempty X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

private instance : Zero (KRV X) := ⟨⟨0, kr_zero_mem⟩⟩
private instance : Add (KRV X) := ⟨fun u v => ⟨u.val + v.val, kr_add_mem u.mem v.mem⟩⟩
private instance : Neg (KRV X) := ⟨fun u => ⟨-u.val, kr_neg_mem u.mem⟩⟩
private instance : Sub (KRV X) := ⟨fun u v => ⟨u.val - v.val, kr_sub_mem u.mem v.mem⟩⟩
private instance : SMul ℝ (KRV X) := ⟨fun c u => ⟨c • u.val, kr_smul_mem c u.mem⟩⟩
private instance : SMul ℕ (KRV X) := ⟨fun n u => ⟨(n : ℝ) • u.val, kr_smul_mem (n : ℝ) u.mem⟩⟩
private instance : SMul ℤ (KRV X) := ⟨fun n u => ⟨(n : ℝ) • u.val, kr_smul_mem (n : ℝ) u.mem⟩⟩

private instance : AddCommGroup (KRV X) where
  add_assoc a b c := KRV.ext (add_assoc a.val b.val c.val)
  zero_add a := KRV.ext (zero_add a.val)
  add_zero a := KRV.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := KRV.ext (neg_add_cancel a.val)
  add_comm a b := KRV.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := KRV.ext (sub_eq_add_neg a.val b.val)

private instance : Module ℝ (KRV X) where
  one_smul a := KRV.ext (one_smul ℝ a.val)
  mul_smul c d a := KRV.ext (mul_smul c d a.val)
  smul_zero c := KRV.ext (smul_zero c)
  smul_add c a b := KRV.ext (smul_add c a.val b.val)
  add_smul c d a := KRV.ext (add_smul c d a.val)
  zero_smul a := KRV.ext (zero_smul ℝ a.val)

private noncomputable instance : Norm (KRV X) := ⟨fun v => (krNorm v.val).toReal⟩

private theorem krvCore : NormedSpace.Core ℝ (KRV X) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_eq_zero_iff := by
    intro v
    have hprop22 := proposition_2_2 (X := X)
    constructor
    · intro h0
      have hfin : krNorm v.val ≠ ∞ := (hprop22.2.2.1 v.val v.mem).ne
      have hkr0 : krNorm v.val = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
      exact KRV.ext (hprop22.2.2.2.1 v.val v.mem hkr0)
    · rintro rfl
      have h0 : krNorm (0 : SignedMeasure X) = 0 := by
        have h := hprop22.2.2.2.2.2.1 0 0 kr_zero_mem; simpa using h
      show (krNorm (0 : SignedMeasure X)).toReal = 0
      simp [h0]
  norm_smul c v := by
    have hprop22 := proposition_2_2 (X := X)
    show (krNorm (c • v.val)).toReal = ‖c‖ * (krNorm v.val).toReal
    rw [hprop22.2.2.2.2.2.1 c v.val v.mem, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]
  norm_triangle u v := by
    have hprop22 := proposition_2_2 (X := X)
    have hfin_u : krNorm u.val ≠ ∞ := (hprop22.2.2.1 u.val u.mem).ne
    have hfin_v : krNorm v.val ≠ ∞ := (hprop22.2.2.1 v.val v.mem).ne
    have hle := hprop22.2.2.2.2.1 u.val u.mem v.val v.mem
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_u, hfin_v⟩) hle
    show (krNorm (u.val + v.val)).toReal ≤ (krNorm u.val).toReal + (krNorm v.val).toReal
    rwa [ENNReal.toReal_add hfin_u hfin_v] at hto

private noncomputable instance : NormedAddCommGroup (KRV X) :=
  NormedAddCommGroup.ofCore krvCore

private noncomputable instance : NormedSpace ℝ (KRV X) :=
  NormedSpace.ofCore krvCore

omit [Nonempty X] [TopologicalSpace.SeparableSpace X] [BorelSpace X] in
private lemma krv_norm_def (v : KRV X) : ‖v‖ = (krNorm v.val).toReal := rfl

omit [TopologicalSpace.SeparableSpace X] in
private lemma krv_sum_val {ι : Type*} (s : Finset ι) (f : ι → KRV X) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).val + (∑ i ∈ s, f i).val = (f a).val + ∑ i ∈ s, (f i).val
    rw [ih]

private lemma abs_krIntegral_le_lip_mul_krNorm
    {μ : SignedMeasure X} (hμ : μ ∈ KR X) {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    |krIntegral μ f| ≤ (L : ℝ) * (krNorm μ).toReal := by
  have hprop22 := proposition_2_2 (X := X)
  have hfin : krNorm μ ≠ ∞ := (hprop22.2.2.1 μ hμ).ne
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hconst : ∀ x, f x = f x₀ := fun x => by
      have := hL.dist_le_mul x x₀; simp at this; exact this
    have hμ_rep := hμ
    rw [hprop22.1] at hμ_rep
    obtain ⟨α, _, p, hp, q, hq, rfl⟩ := hμ_rep
    have : IsProbabilityMeasure p := hp.1
    have : IsProbabilityMeasure q := hq.1
    rw [krIntegral_smul α (kr_diff_mem hp hq) hL, krIntegral_diff hp hq hL]
    simp [hconst, integral_const]
  · have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
    have hlip1 : LipschitzWith 1 (fun x => (L : ℝ)⁻¹ * f x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hL_pos)]
        have h1 := hL.dist_le_mul x y; rw [Real.dist_eq] at h1
        calc (L : ℝ)⁻¹ * |f x - f y| ≤ (L : ℝ)⁻¹ * ((L : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
          _ = dist x y := by field_simp [hL_pos.ne']
    have hkr_scale : krIntegral μ (fun x => (L : ℝ)⁻¹ * f x) = (L : ℝ)⁻¹ * krIntegral μ f := by
      unfold krIntegral
      rw [integral_const_mul, integral_const_mul]; ring
    have hle_norm : ENNReal.ofReal |krIntegral μ (fun x => (L : ℝ)⁻¹ * f x)| ≤ krNorm μ :=
      le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal |krIntegral μ g|) _ hlip1
    have hto := ENNReal.toReal_mono hfin hle_norm
    rw [ENNReal.toReal_ofReal (abs_nonneg _), hkr_scale, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)] at hto
    have hmul := mul_le_mul_of_nonneg_left hto hL_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at hmul

private noncomputable def toLipFn (e : X) (ℓ : StrongDual ℝ (KRV X)) (x : X) : ℝ :=
  ℓ ⟨diff (Measure.dirac x) (Measure.dirac e), kr_diff_mem (dirac_mem_delta1 x) (dirac_mem_delta1 e)⟩

private lemma strongDual_eq_krIntegral (e : X) (ℓ : StrongDual ℝ (KRV X)) :
    LipschitzWith ‖ℓ‖₊ (toLipFn e ℓ) ∧ ∀ v : KRV X, ℓ v = krIntegral v.val (toLipFn e ℓ) := by
  have hprop22 := proposition_2_2 (X := X)
  let δdiff : X → X → KRV X := fun x y =>
    ⟨diff (Measure.dirac x) (Measure.dirac y), kr_diff_mem (dirac_mem_delta1 x) (dirac_mem_delta1 y)⟩
  have hu_lip : LipschitzWith ‖ℓ‖₊ (toLipFn e ℓ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    have hsub : δdiff x e - δdiff y e = δdiff x y := by
      apply KRV.ext; ext E hE
      change (diff (Measure.dirac x) (Measure.dirac e) - diff (Measure.dirac y) (Measure.dirac e)) E =
        diff (Measure.dirac x) (Measure.dirac y) E
      simp only [diff, sub_apply]; ring
    have hdiff_u : toLipFn e ℓ x - toLipFn e ℓ y = ℓ (δdiff x y) := by
      dsimp only [toLipFn]; rw [← map_sub, hsub]
    rw [hdiff_u]
    have hnorm_le : ‖δdiff x y‖ ≤ dist x y := by
      rw [krv_norm_def]
      have h1 : krNorm (diff (Measure.dirac x) (Measure.dirac y)) = W1 (Measure.dirac x) (Measure.dirac y) := by
        simpa using hprop22.2.1 1 zero_le_one (Measure.dirac x) (dirac_mem_delta1 x)
          (Measure.dirac y) (dirac_mem_delta1 y)
      change (krNorm (diff (Measure.dirac x) (Measure.dirac y))).toReal ≤ dist x y
      rw [h1]
      have h2 := ENNReal.toReal_mono (edist_ne_top x y) (w1_dirac_le x y)
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h2
    calc |ℓ (δdiff x y)| = ‖ℓ (δdiff x y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖δdiff x y‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * dist x y := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg ℓ)
      _ = (‖ℓ‖₊ : ℝ) * dist x y := rfl
  refine ⟨hu_lip, fun v => ?_⟩
  have hfs : ∀ v₀ : KRV X, IsFinitelySupported v₀.val → ℓ v₀ = krIntegral v₀.val (toLipFn e ℓ) := by
    rintro v₀ ⟨s, c, hv₀_eq⟩
    have hsum_c : ∑ x ∈ s, c x = 0 := by
      have h0 : v₀.val Set.univ = 0 := v₀.mem.1
      rw [hv₀_eq] at h0
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.toSignedMeasure_apply,
        if_pos MeasurableSet.univ, Measure.real, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, ENNReal.toReal_one, smul_eq_mul, mul_one] at h0
      exact h0
    have hv₀_decomp : v₀ = ∑ x ∈ s, c x • δdiff x e := by
      apply KRV.ext; rw [krv_sum_val]; ext E hE
      rw [hv₀_eq]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      change ∑ x ∈ s, (c x • (Measure.dirac x).toSignedMeasure) E =
        ∑ x ∈ s, (c x • diff (Measure.dirac x) (Measure.dirac e)) E
      simp only [smul_apply, diff, toSM_eq, sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum_c, zero_mul, sub_zero]
    have hkr_sum : ∀ (t : Finset X),
        krIntegral (∑ x ∈ t, c x • (δdiff x e).val) (toLipFn e ℓ) = ∑ x ∈ t, c x * toLipFn e ℓ x := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := krIntegral_smul 0 (δdiff e e).mem hu_lip
        simpa using h0
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : c a • (δdiff a e).val ∈ KR X := kr_smul_mem (c a) (δdiff a e).mem
        have h2 : ∑ x ∈ t, c x • (δdiff x e).val ∈ KR X := by
          have : ∑ x ∈ t, c x • (δdiff x e).val = (∑ x ∈ t, c x • δdiff x e).val := by
            rw [krv_sum_val]; rfl
          rw [this]; exact (∑ x ∈ t, c x • δdiff x e).mem
        rw [krIntegral_add h1 h2 hu_lip, krIntegral_smul (c a) (δdiff a e).mem hu_lip,
            krIntegral_diff (dirac_mem_delta1 a) (dirac_mem_delta1 e) hu_lip, ih]
        have hue : toLipFn e ℓ e = 0 := by
          have he0 : δdiff e e = 0 := by
            apply KRV.ext; change diff (Measure.dirac e) (Measure.dirac e) = 0; simp [diff]
          change ℓ (δdiff e e) = 0; rw [he0, map_zero]
        rw [integral_dirac, integral_dirac, hue, sub_zero]
    rw [hv₀_decomp, map_sum, krv_sum_val]
    simp only [map_smul, smul_eq_mul]
    exact (hkr_sum s).symm
  have hdiff_zero : |ℓ v - krIntegral v.val (toLipFn e ℓ)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set M : ℝ := 2 * ‖ℓ‖ + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg ℓ]
    obtain ⟨μ₀, hμ₀_KR, hμ₀_fs, hμ₀_dist⟩ := hprop22.2.2.2.2.2.2 v.val v.mem (ε / M) (div_pos hε hM_pos)
    let v₀ : KRV X := ⟨μ₀, hμ₀_KR⟩
    have hnorm_sub : ‖v - v₀‖ ≤ ε / M := by
      rw [krv_norm_def]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ₀_dist
      rwa [ENNReal.toReal_ofReal (div_pos hε hM_pos).le] at hto
    have hkr_sub : krIntegral (v - v₀).val (toLipFn e ℓ) = krIntegral v.val (toLipFn e ℓ) - krIntegral v₀.val (toLipFn e ℓ) := by
      have hv_eq : v.val = (v - v₀).val + v₀.val := (sub_add_cancel v.val v₀.val).symm
      have h1 := krIntegral_add (v - v₀).mem v₀.mem hu_lip
      rw [← hv_eq] at h1; linarith
    have heq0 : ℓ v₀ = krIntegral v₀.val (toLipFn e ℓ) := hfs v₀ hμ₀_fs
    have h1' : |ℓ (v - v₀)| ≤ ‖ℓ‖ * ‖v - v₀‖ := by
      simpa [Real.norm_eq_abs] using ℓ.le_opNorm (v - v₀)
    have h1 : |ℓ (v - v₀)| ≤ ‖ℓ‖ * (ε / M) :=
      h1'.trans (mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg ℓ))
    have h2 : |krIntegral (v - v₀).val (toLipFn e ℓ)| ≤ ‖ℓ‖ * (ε / M) :=
      (abs_krIntegral_le_lip_mul_krNorm (v - v₀).mem hu_lip).trans
        (mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg ℓ))
    have hrew : ℓ v - krIntegral v.val (toLipFn e ℓ) = ℓ (v - v₀) - krIntegral (v - v₀).val (toLipFn e ℓ) := by
      rw [map_sub, hkr_sub, heq0]; ring
    rw [zero_add, hrew]
    calc |ℓ (v - v₀) - krIntegral (v - v₀).val (toLipFn e ℓ)|
        ≤ |ℓ (v - v₀)| + |krIntegral (v - v₀).val (toLipFn e ℓ)| := abs_sub _ _
      _ ≤ ‖ℓ‖ * (ε / M) + ‖ℓ‖ * (ε / M) := add_le_add h1 h2
      _ = (2 * ‖ℓ‖) * (ε / M) := by ring
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (div_pos hε hM_pos).le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  linarith [abs_eq_zero.mp hdiff_zero]

private lemma forward_nonempty (R : Measure X → Measure X → Prop) (hR : IsPreorderOn (Delta1 X) R)
    (hlip : IsLipschitzPref R) (haff : IsAffine (Delta1 X) R) :
    ∃ U : Set (X → ℝ), RepresentedBy U R := by
  obtain ⟨e⟩ := ‹Nonempty X›
  have hprop22 := proposition_2_2 (X := X)
  have hlem45 := lemma_4_5 R hR hlip haff
  let CV : Set (KRV X) := {v | v.val ∈ coneC R}
  have hCV_conv : Convex ℝ CV := fun a ha b hb s t hs ht hst => by
    have hs' : s = 1 - t := by linarith
    subst hs'
    exact hlem45.2.1 a.val ha b.val hb t ht (by linarith)
  have hCV_cl : IsClosed CV := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro v hv
    obtain ⟨r, hr_pos, hr⟩ := hlem45.2.2.1 v.val v.mem hv
    refine ⟨r, hr_pos, fun w hw hwC => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hle := hr w.val hwC
    have hfin : krNorm (v.val - w.val) ≠ ∞ := (hprop22.2.2.1 (v.val - w.val) (v - w).mem).ne
    have hto : r ≤ ‖v - w‖ := by
      rw [krv_norm_def]
      have h1 := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_ofReal hr_pos.le] at h1
    rw [norm_sub_rev] at hw
    linarith
  have hCV_zero : (0 : KRV X) ∈ CV :=
    ⟨0, le_rfl, Measure.dirac e, dirac_mem_delta1 e, Measure.dirac e, dirac_mem_delta1 e,
      hR.1 _ (dirac_mem_delta1 e), by show (0 : SignedMeasure X) = 0 • diff _ _; simp⟩
  have hCV_cone : ∀ v ∈ CV, ∀ t : ℝ, 0 ≤ t → t • v ∈ CV := by
    rintro v ⟨α, hα, p, hp, q, hq, hpq, hv_eq⟩ t ht
    refine ⟨t * α, mul_nonneg ht hα, p, hp, q, hq, hpq, ?_⟩
    change t • v.val = (t * α) • diff p q
    rw [hv_eq, mul_smul]
  let U : Set (X → ℝ) := {u | ∃ ℓ : StrongDual ℝ (KRV X), (∀ v ∈ CV, 0 ≤ ℓ v) ∧ u = toLipFn e ℓ}
  refine ⟨U, ?_, ?_⟩
  · rintro u ⟨ℓ, _, rfl⟩
    exact ⟨‖ℓ‖₊, (strongDual_eq_krIntegral e ℓ).1⟩
  · intro p hp q hq
    let vpq : KRV X := ⟨diff p q, kr_diff_mem hp hq⟩
    have hpair : ∀ ℓ : StrongDual ℝ (KRV X), ℓ vpq = ∫ x, toLipFn e ℓ x ∂p - ∫ x, toLipFn e ℓ x ∂q := fun ℓ => by
      have hspec := strongDual_eq_krIntegral e ℓ
      rw [hspec.2 vpq, krIntegral_diff hp hq hspec.1]
    constructor
    · rintro hpq u ⟨ℓ, hℓ_pos, rfl⟩
      have hvC : vpq ∈ CV := (hlem45.2.2.2 p hp q hq).mp hpq
      have hnn : 0 ≤ ℓ vpq := hℓ_pos vpq hvC
      rw [hpair ℓ] at hnn; linarith
    · intro hall
      rw [hlem45.2.2.2 p hp q hq]
      by_contra hnotC
      have hv_notC : vpq ∉ CV := hnotC
      obtain ⟨ℓ, α, hℓ_lt, hℓ_gt⟩ := geometric_hahn_banach_point_closed hCV_conv hCV_cl hv_notC
      have hα_neg : α < 0 := by have := hℓ_gt 0 hCV_zero; simpa using this
      have hℓ_nn : ∀ v ∈ CV, 0 ≤ ℓ v := fun v hv => by
        by_contra hneg; push Not at hneg
        set t : ℝ := (α - 1) / ℓ v
        have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hneg
        have hlt := hℓ_gt (t • v) (hCV_cone v hv t ht_pos.le)
        rw [map_smul, smul_eq_mul] at hlt
        have hcancel : t * ℓ v = α - 1 := div_mul_cancel₀ _ hneg.ne
        linarith
      have hu_le : ∫ x, toLipFn e ℓ x ∂q ≤ ∫ x, toLipFn e ℓ x ∂p := hall (toLipFn e ℓ) ⟨ℓ, hℓ_nn, rfl⟩
      have hlt0 : ℓ vpq < 0 := hℓ_lt.trans hα_neg
      rw [hpair ℓ] at hlt0
      linarith

end KRVInstances

end LipBernoulliThm46

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (R : Measure X → Measure X → Prop) (hR : IsPreorderOn (Delta1 X) R) :
    (IsLipschitzPref R ∧ IsAffine (Delta1 X) R) ↔ ∃ U : Set (X → ℝ), RepresentedBy U R := by
  constructor
  · rintro ⟨hlip, haff⟩
    by_cases hne : Nonempty X
    · have : Nonempty X := hne
      exact LipBernoulliThm46.forward_nonempty R hR hlip haff
    · have : IsEmpty X := not_nonempty_iff.mp hne
      have hEmpty : ∀ p : Measure X, p ∉ Delta1 X := fun p hp => by
        have : IsProbabilityMeasure p := hp.1
        have h0 : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
        have h1 : p Set.univ = 1 := measure_univ
        rw [h0, measure_empty] at h1
        exact zero_ne_one h1
      exact ⟨∅, fun _ h => False.elim h, fun p hp => False.elim (hEmpty p hp)⟩
  · rintro ⟨U, hU, hrep⟩
    have h42 := proposition_4_2 U hU R hrep
    exact ⟨h42.2, h42.1⟩
