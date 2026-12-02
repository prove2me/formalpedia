-- Prove2me | solution 1 for SkipListConc.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:12.99099+00:00
-- url     : https://prove2.me/submissions/96131dd4-86b8-4fc5-b26e-7031e24db786

import Mathlib
import Definitions.hex_ad.hex_e9.Def_SkipListConc_geom0
import Definitions.hex_b7.hex_fa.Def_SkipListConc_IsThick
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_e9.hex_00.Def_SkipListConc_incrementPMF
import Definitions.hex_5b.hex_93.Def_SkipListConc_heightPMF

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L32

open SkipListConc

lemma geom0_singleton (p : ℝ) (g : ℕ) : geom0 p {g} = ENNReal.ofReal ((1 - p) * p ^ g) := by
  unfold geom0
  rw [Measure.sum_apply _ (measurableSet_singleton g)]
  rw [tsum_eq_single g]
  · simp
  · intro k hk
    simp [hk.symm]

lemma geom_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma geom0_prob (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (geom0 p) := by
  refine ⟨?_⟩
  unfold geom0
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have := geom_sum (1 - p) (by linarith) (by linarith)
  simp only [sub_sub_cancel] at this
  simpa using this

lemma slice (p : ℝ) (n r : ℕ) :
    geom0 p {g | n + g = r} = if n ≤ r then ENNReal.ofReal ((1 - p) * p ^ (r - n)) else 0 := by
  split_ifs with h
  · have : {g : ℕ | n + g = r} = {r - n} := by
      ext g; simp; omega
    rw [this, geom0_singleton]
  · have : {g : ℕ | n + g = r} = ∅ := by
      ext g; simp; omega
    rw [this]; simp

lemma thick_of_prod {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (a : β → ℕ) (ha : Measurable a) (ha1 : ∀ᵐ b ∂ν, 1 ≤ a b) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    IsThick p (fun r => ((ν.prod (geom0 p)) {q | a q.1 + q.2 = r}).toReal) := by
  have : IsProbabilityMeasure (geom0 p) := geom0_prob p hp0 hp1
  have hmeas : ∀ r : ℕ, MeasurableSet {q : β × ℕ | a q.1 + q.2 = r} := by
    intro r
    have : Measurable (fun q : β × ℕ => a q.1 + q.2) :=
      (ha.comp measurable_fst).add measurable_snd
    exact this (measurableSet_singleton r)
  have hform : ∀ r : ℕ, (ν.prod (geom0 p)) {q | a q.1 + q.2 = r} =
      ∫⁻ b, (if a b ≤ r then ENNReal.ofReal ((1 - p) * p ^ (r - a b)) else 0) ∂ν := by
    intro r
    rw [Measure.prod_apply (hmeas r)]
    refine lintegral_congr (fun b => ?_)
    have : Prod.mk b ⁻¹' {q : β × ℕ | a q.1 + q.2 = r} = {g | a b + g = r} := by
      ext g; simp
    rw [this, slice]
  have hm : ∀ r, Measurable (fun b => (if a b ≤ r then ENNReal.ofReal ((1 - p) * p ^ (r - a b)) else 0)) := by
    intro r
    exact Measurable.ite (measurableSet_le ha measurable_const) (by fun_prop) measurable_const
  have hfin : ∀ r, (ν.prod (geom0 p)) {q | a q.1 + q.2 = r} ≠ ⊤ := fun r => measure_ne_top _ _
  refine ⟨hp0, hp1.le, fun r => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · simp only
    rw [hform 0]
    have : (∫⁻ b, (if a b ≤ 0 then ENNReal.ofReal ((1 - p) * p ^ (0 - a b)) else 0) ∂ν) = 0 := by
      rw [lintegral_eq_zero_iff' ?_]
      · filter_upwards [ha1] with b hb
        have : ¬ a b ≤ 0 := by omega
        simp [this]
      · exact (hm 0).aemeasurable
    rw [this]; simp
  · have hdisj : Pairwise (Function.onFun Disjoint fun r : ℕ => {q : β × ℕ | a q.1 + q.2 = r}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro q hi hj
      exact hij (hi.symm.trans hj)
    have hU : (⋃ r : ℕ, {q : β × ℕ | a q.1 + q.2 = r}) = Set.univ := by
      ext q; simp
    have h1 := measure_iUnion hdisj hmeas (μ := ν.prod (geom0 p))
    rw [hU, measure_univ] at h1
    have hs : Summable (fun r => ((ν.prod (geom0 p)) {q | a q.1 + q.2 = r}).toReal) :=
      ENNReal.summable_toReal (by rw [← h1]; exact ENNReal.one_ne_top)
    have := hs.hasSum
    rw [← ENNReal.tsum_toReal_eq hfin, ← h1] at this
    simpa using this
  · intro ℓ hℓ
    simp only
    rw [hform ℓ, hform (ℓ - 1)]
    have key : ENNReal.ofReal p * (∫⁻ b, (if a b ≤ ℓ - 1 then ENNReal.ofReal ((1 - p) * p ^ (ℓ - 1 - a b)) else 0) ∂ν) ≤
        ∫⁻ b, (if a b ≤ ℓ then ENNReal.ofReal ((1 - p) * p ^ (ℓ - a b)) else 0) ∂ν := by
      rw [← lintegral_const_mul _ (hm _)]
      apply lintegral_mono
      intro b
      by_cases h : a b ≤ ℓ - 1
      · have h2 : a b ≤ ℓ := by omega
        simp only [h, h2, if_true]
        rw [← ENNReal.ofReal_mul hp0.le]
        apply ENNReal.ofReal_le_ofReal
        have : ℓ - a b = (ℓ - 1 - a b) + 1 := by omega
        rw [this, pow_succ]
        nlinarith
      · simp [h]
    have hf1 := hfin (ℓ - 1)
    have hf2 := hfin ℓ
    rw [hform ℓ, hform (ℓ - 1)] at *
    have := ENNReal.toReal_mono hf2 key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le] at this


lemma part1' (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] (J G : Ω' → ℕ) (hJ : Measurable J)
    (hG : Measurable G) (hJ1 : ∀ ω, 1 ≤ J ω) (hGl : P'.map G = geom0 p)
    (hind : IndepFun J G P') :
    IsThick p (fun r => (P' {ω | J ω + G ω = r}).toReal) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hJ.aemeasurable hG.aemeasurable).1 hind
  rw [hGl] at h
  have : IsProbabilityMeasure (P'.map J) := Measure.isProbabilityMeasure_map hJ.aemeasurable
  have key := thick_of_prod (P'.map J) id measurable_id ?_ p hp0 hp1
  · convert key using 2 with r
    have hS : MeasurableSet {q : ℕ × ℕ | id q.1 + q.2 = r} :=
      ((measurable_fst.add measurable_snd) (measurableSet_singleton r) : _)
    rw [← h, Measure.map_apply (hJ.prodMk hG) hS]
    rfl
  · rw [ae_map_iff hJ.aemeasurable (by measurability)]
    exact Filter.Eventually.of_forall hJ1

lemma part2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (μJ : Measure (ℕ → Fin K))
    (hμ : IsProbabilityMeasure μJ) (c : ℕ) : IsThick p (incrementPMF p μJ c) := by
  have hm : Measurable (fun f : ℕ → Fin K => ((f c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp (measurable_pi_apply c)
  exact thick_of_prod μJ _ hm (Filter.Eventually.of_forall (fun _ => by omega)) p hp0 hp1

lemma part3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (x : α) : IsThick p (heightPMF P p ξ x 1) := by
  have hμ := hξ.isProbabilityMeasure_jump
  have := part2 p hp0 hp1 K μJ hμ 0
  have hP := hξ.isProbabilityMeasure
  convert this using 1
  funext r
  unfold heightPMF incrementPMF
  congr 1
  have hS : MeasurableSet {q : ℝ × (ℕ → Fin K) × ℕ | ((q.2.1 0 : ℕ) + 1) + q.2.2 = r} := by
    have : Measurable (fun q : ℝ × (ℕ → Fin K) × ℕ => ((q.2.1 0 : ℕ) + 1) + q.2.2) :=
      ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
        (measurable_snd.comp measurable_snd)
    exact this (measurableSet_singleton r)
  have e : {ω | height p ξ x 1 ω = r} = ξ (x, 1) ⁻¹' {q : ℝ × (ℕ → Fin K) × ℕ | ((q.2.1 0 : ℕ) + 1) + q.2.2 = r} := by
    ext ω; simp [height]
  rw [e, ← Measure.map_apply (hξ.measurable _) hS, hξ.law]
  have : IsProbabilityMeasure (geom0 p) := geom0_prob p hp0 hp1
  rw [Measure.prod_apply hS]
  have : ∀ t : ℝ, (Prod.mk t ⁻¹' {q : ℝ × (ℕ → Fin K) × ℕ | ((q.2.1 0 : ℕ) + 1) + q.2.2 = r}) =
      {q : (ℕ → Fin K) × ℕ | ((q.1 0 : ℕ) + 1) + q.2 = r} := by
    intro t; ext q; simp
  simp only [this]
  rw [lintegral_const, Measure.restrict_apply_univ]
  simp

end SkipListConc.Dev.L32

namespace SkipListConc

theorem chk_lemma_3_2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (J G : Ω' → ℕ), Measurable J → Measurable G → (∀ ω, 1 ≤ J ω) →
        P'.map G = geom0 p → IndepFun J G P' →
        IsThick p (fun r => (P' {ω | J ω + G ω = r}).toReal)) ∧
      (∀ (K : ℕ), 1 ≤ K → ∀ (μJ : Measure (ℕ → Fin K)), IsProbabilityMeasure μJ →
        ∀ c : ℕ, 1 ≤ c → IsThick p (incrementPMF p μJ c)) ∧
      (∀ (K : ℕ), 1 ≤ K → ∀ {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ x : α, IsThick p (heightPMF P p ξ x 1)) :=
  ⟨fun P' _ J G hJ hG hJ1 hGl hind => Dev.L32.part1' p hp0 hp1 P' J G hJ hG hJ1 hGl hind,
    fun K _ μJ hμ c _ => Dev.L32.part2 p hp0 hp1 K μJ hμ c,
    fun K _ _ _ _ P μJ ξ hξ x => Dev.L32.part3 p hp0 hp1 K P μJ ξ hξ x⟩

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_3_2 := @SkipListConc.chk_lemma_3_2
