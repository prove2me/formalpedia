-- Prove2me | solution 1 for StochMatchPoly.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:11:49.879302+00:00
-- url     : https://prove2.me/submissions/93e0ac80-c04e-4862-be06-e3677615365e

import Mathlib
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

noncomputable def unif : Measure ℝ := (2 : ENNReal)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : NullSingletonClass unif := by
  constructor
  intro x
  rw [unif, Measure.smul_apply, measure_singleton, smul_zero]

lemma xiLaw_eq : xiLaw V = Measure.pi fun _ : V => unif := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [xiLaw, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [unif, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

instance : IsProbabilityMeasure (xiLaw V) := by
  rw [xiLaw_eq]; infer_instance

lemma mp_update (v : V) :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2)
      ((xiLaw V).prod unif) (xiLaw V) := by
  have hm : Measurable (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) := by
    apply measurable_pi_lambda
    intro a
    by_cases h : a = v
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply a).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [xiLaw_eq]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s v Set.univ)) ×ˢ s v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro a
        by_cases ha : a = v
        · subst ha; simp
        · rw [Function.update_of_ne ha]
          simpa [Function.update_of_ne ha] using h a
      · simpa using h v
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a = v
      · subst ha; simpa using h2
      · rw [Function.update_of_ne ha]
        simpa [Function.update_of_ne ha] using h1 a
  rw [this, Measure.prod_prod, Measure.pi_pi]
  have e : (fun i => unif (Function.update s v Set.univ i)) =
      Function.update (fun i => unif (s i)) v 1 := by
    funext i
    by_cases hi : i = v
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [e, Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, mul_comm,
    Finset.sdiff_singleton_eq_erase]
  exact Finset.mul_prod_erase Finset.univ (fun i => unif (s i)) (Finset.mem_univ v)

lemma integral_split (v : V) (f : (V → ℝ) → ℝ) (hf : Integrable f (xiLaw V)) :
    ∫ ξ, f ξ ∂(xiLaw V) = ∫ ξ, ∫ t, f (Function.update ξ v t) ∂unif ∂(xiLaw V) := by
  have h := mp_update (V := V) v
  conv_lhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.aestronglyMeasurable)]
  exact integral_prod _ (h.integrable_comp_of_integrable hf)

lemma meas_coverScore (θ : V → ℝ) (L : Finset (Sym2 V)) :
    Measurable (fun ξ : V → ℝ => coverScore (θ + ξ) L) := by
  unfold coverScore
  apply Finset.measurable_sum
  intro v _
  simp only [Pi.add_apply]
  exact measurable_const.add (measurable_pi_apply v)

lemma meas_ci (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) :
    Measurable (fun ξ : V → ℝ => coverIndicator S (θ + ξ) v) := by
  unfold coverIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  apply Measurable.setOf
  refine Measurable.exists fun L => ?_
  refine Measurable.and measurable_const (Measurable.and measurable_const
    (Measurable.and measurable_const ?_))
  refine Measurable.forall fun L' => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const
    (Measurable.imp measurable_const ?_))
  exact Measurable.lt (meas_coverScore θ L') (meas_coverScore θ L)

lemma ci_cases (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) :
    coverIndicator S w v = 0 ∨ coverIndicator S w v = 1 := by
  unfold coverIndicator
  split_ifs <;> simp

lemma ci_nonneg (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : 0 ≤ coverIndicator S w v := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

lemma ci_le_one (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : coverIndicator S w v ≤ 1 := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

lemma int_ci (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) (μ : Measure (V → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun ξ : V → ℝ => coverIndicator S (θ + ξ) v) μ := by
  refine Integrable.of_bound (meas_ci S θ v).aestronglyMeasurable 1 (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ci_nonneg _ _ _)]
  exact ci_le_one _ _ _

lemma edgeWeight_nonneg (q : Sym2 V → ℝ) (E S : Finset (Sym2 V))
    (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1) : 0 ≤ edgeWeight q E S := by
  unfold edgeWeight
  refine Finset.prod_nonneg fun e he => ?_
  split_ifs
  · exact (hq e he).1
  · linarith [(hq e he).2]

lemma sum_edgeWeight (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) :
    ∑ S ∈ E.powerset, edgeWeight q E S = 1 := by
  have h : ∏ e ∈ E, (q e + (1 - q e)) = 1 := Finset.prod_eq_one fun e _ => by ring
  rw [Finset.prod_add] at h
  rw [← h]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  unfold edgeWeight
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  congr 2
  ext e
  simp

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.E12

open StochMatchPoly Dev.Com

variable {V : Type*} [Fintype V]

lemma score_update (θ ξ : V → ℝ) (v : V) (t : ℝ) (L : Finset (Sym2 V)) :
    coverScore (θ + Function.update ξ v t) L =
      coverScore (θ + Function.update ξ v 0) L + if v ∈ covered L then t else 0 := by
  unfold coverScore
  have : ∀ u, (θ + Function.update ξ v t) u =
      (θ + Function.update ξ v 0) u + if u = v then t else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- In the single coordinate `ξ v`, the coverage indicator of `v` is a threshold. -/
lemma threshold (S : Finset (Sym2 V)) (θ ξ : V → ℝ) (v : V) :
    (∀ t, coverIndicator S (θ + Function.update ξ v t) v = 0) ∨
      ∃ c, ∀ t, coverIndicator S (θ + Function.update ξ v t) v = if c < t then 1 else 0 := by
  set w0 := θ + Function.update ξ v 0 with hw0
  set P := S.powerset.filter (fun L => IsMatchingSet L ∧ v ∈ covered L) with hP
  set N := S.powerset.filter (fun L => IsMatchingSet L ∧ v ∉ covered L) with hN
  have hNne : N.Nonempty := ⟨∅, by simp [hN, IsMatchingSet, covered]⟩
  have key : ∀ t, (∃ L ⊆ S, IsMatchingSet L ∧ v ∈ covered L ∧
      ∀ L' ⊆ S, IsMatchingSet L' → v ∉ covered L' →
        coverScore (θ + Function.update ξ v t) L' < coverScore (θ + Function.update ξ v t) L) ↔
      ∃ L ∈ P, N.sup' hNne (coverScore w0) - coverScore w0 L < t := by
    intro t
    have e : ∀ L L' : Finset (Sym2 V), v ∈ covered L → v ∉ covered L' →
        (coverScore (θ + Function.update ξ v t) L' < coverScore (θ + Function.update ξ v t) L ↔
          coverScore w0 L' < t + coverScore w0 L) := by
      intro L L' h h'
      rw [score_update θ ξ v t L, score_update θ ξ v t L', if_pos h, if_neg h', ← hw0,
        add_zero, add_comm (coverScore w0 L)]
    constructor
    · rintro ⟨L, hL, mL, hv, h⟩
      refine ⟨L, by simp [hP, hL, mL, hv], ?_⟩
      rw [sub_lt_iff_lt_add, Finset.sup'_lt_iff]
      intro L' hL'
      rw [hN, Finset.mem_filter, Finset.mem_powerset] at hL'
      exact (e L L' hv hL'.2.2).1 (h L' hL'.1 hL'.2.1 hL'.2.2)
    · rintro ⟨L, hL, h⟩
      rw [hP, Finset.mem_filter, Finset.mem_powerset] at hL
      rw [sub_lt_iff_lt_add, Finset.sup'_lt_iff] at h
      refine ⟨L, hL.1, hL.2.1, hL.2.2, fun L' h1 h2 h3 => ?_⟩
      exact (e L L' hL.2.2 h3).2 (h L' (by simp [hN, h1, h2, h3]))
  by_cases hPne : P.Nonempty
  · right
    refine ⟨P.inf' hPne (fun L => N.sup' hNne (coverScore w0) - coverScore w0 L), fun t => ?_⟩
    unfold coverIndicator
    refine if_congr ((key t).trans ?_) rfl rfl
    rw [Finset.inf'_lt_iff]
  · left
    intro t
    unfold coverIndicator
    rw [if_neg]
    rw [key t]
    rintro ⟨L, hL, _⟩
    exact hPne ⟨L, hL⟩

lemma unif_Ioc (a b : ℝ) : unif.real (Set.Ioc a b) ≤ max (b - a) 0 / 2 := by
  rw [measureReal_def, unif, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have h1 : (volume.restrict (Set.Icc (-1) 1) (Set.Ioc a b)).toReal ≤ max (b - a) 0 := by
    refine (ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (Measure.restrict_apply_le _ _)).trans ?_
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal']
  have h2 : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by simp
  rw [h2]
  linarith

lemma thr_diff (c c' h : ℝ) (hc : c' = c - h) :
    |∫ t, ((if c' < t then (1:ℝ) else 0) - if c < t then 1 else 0) ∂unif| ≤ |h| / 2 := by
  have main : ∀ a b : ℝ, a ≤ b →
      |∫ t, ((if a < t then (1:ℝ) else 0) - if b < t then 1 else 0) ∂unif| ≤ (b - a) / 2 := by
    intro a b hab
    have e : (fun t => (if a < t then (1:ℝ) else 0) - if b < t then 1 else 0) =
        (Set.Ioc a b).indicator 1 := by
      funext t
      simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
      by_cases h1 : a < t <;> by_cases h2 : b < t
      · rw [if_pos h1, if_pos h2, if_neg (fun h => absurd h.2 (not_le.2 h2))]; ring
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, not_lt.1 h2⟩]; ring
      · exact absurd (lt_of_le_of_lt hab h2) h1
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; ring
    rw [e, integral_indicator_one measurableSet_Ioc, abs_of_nonneg measureReal_nonneg]
    have := unif_Ioc a b
    rwa [max_eq_left (by linarith)] at this
  rcases le_total c' c with hle | hle
  · have := main c' c hle
    have h0 : 0 ≤ h := by linarith
    rw [abs_of_nonneg h0]
    have e : c - c' = h := by linarith
    rwa [e] at this
  · have := main c c' hle
    have h0 : h ≤ 0 := by linarith
    rw [abs_of_nonpos h0]
    have e : c' - c = -h := by linarith
    rw [e] at this
    rw [show (fun t => (if c' < t then (1:ℝ) else 0) - if c < t then 1 else 0) =
      fun t => -((if c < t then (1:ℝ) else 0) - if c' < t then 1 else 0) by
        funext t; ring, integral_neg, abs_neg]
    exact this

lemma one_coord (S : Finset (Sym2 V)) (θ ξ : V → ℝ) (v : V) (h : ℝ) :
    |∫ t, (coverIndicator S (Function.update θ v (θ v + h) + Function.update ξ v t) v -
      coverIndicator S (θ + Function.update ξ v t) v) ∂unif| ≤ |h| / 2 := by
  have shift : ∀ t, Function.update θ v (θ v + h) + Function.update ξ v t =
      θ + Function.update ξ v (t + h) := by
    intro t
    funext u
    by_cases hu : u = v
    · subst hu; simp; ring
    · simp [hu]
  simp only [shift]
  rcases threshold S θ ξ v with h0 | ⟨c, hc⟩
  · simp only [h0, sub_self, integral_zero, abs_zero]
    positivity
  · simp only [hc]
    have : ∀ t, (c < t + h) = (c - h < t) := fun t => propext sub_lt_iff_lt_add.symm
    simp only [this]
    exact thr_diff c (c - h) h rfl

lemma per_S (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) (h : ℝ) :
    |∫ ξ, coverIndicator S (Function.update θ v (θ v + h) + ξ) v ∂(xiLaw V) -
      ∫ ξ, coverIndicator S (θ + ξ) v ∂(xiLaw V)| ≤ |h| / 2 := by
  have i1 := int_ci S (Function.update θ v (θ v + h)) v (xiLaw V)
  have i2 := int_ci S θ v (xiLaw V)
  have i3 : Integrable (fun ξ => coverIndicator S (Function.update θ v (θ v + h) + ξ) v -
      coverIndicator S (θ + ξ) v) (xiLaw V) := i1.sub i2
  rw [← integral_sub i1 i2, integral_split v _ i3]
  have := norm_integral_le_of_norm_le_const (μ := xiLaw V) (C := |h| / 2)
    (f := fun ξ => ∫ t, (coverIndicator S (Function.update θ v (θ v + h) + Function.update ξ v t) v -
      coverIndicator S (θ + Function.update ξ v t) v) ∂unif)
    (ae_of_all _ fun ξ => one_coord S θ ξ v h)
  simpa using this

end StochMatchPoly.Dev.E12

namespace StochMatchPoly

theorem chk_eq_12 {V : Type*} [Fintype V] (G : SimpleGraph V) (q : Sym2 V → ℝ)
    (hq : ∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1) (θ : V → ℝ) (v : V) (h : ℝ) :
    |mθ q G.edgeFinset (Function.update θ v (θ v + h)) v - mθ q G.edgeFinset θ v| ≤
      |h| / 2 := by
  unfold mθ pertExpect
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ S ∈ G.edgeFinset.powerset,
      |edgeWeight q G.edgeFinset S *
          ∫ ξ, coverIndicator S (Function.update θ v (θ v + h) + ξ) v ∂(xiLaw V) -
        edgeWeight q G.edgeFinset S * ∫ ξ, coverIndicator S (θ + ξ) v ∂(xiLaw V)| ≤
        edgeWeight q G.edgeFinset S * (|h| / 2) := by
    intro S _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Dev.Com.edgeWeight_nonneg q _ S hq)]
    exact mul_le_mul_of_nonneg_left (Dev.E12.per_S S θ v h) (Dev.Com.edgeWeight_nonneg q _ S hq)
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul, Dev.Com.sum_edgeWeight, one_mul]

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_eq_12 := @StochMatchPoly.chk_eq_12
