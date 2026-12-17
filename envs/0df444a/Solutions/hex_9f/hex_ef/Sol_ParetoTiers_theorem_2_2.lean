-- Prove2me | solution 2 for ParetoTiers.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:07.846321+00:00
-- url     : https://prove2.me/submissions/e4fb7693-5bc1-43b6-9012-d57ba2fe035e

import Theorems.hex_83.hex_ca.Thm_ParetoTiers_equal_thirds_contraction
import Theorems.hex_6b.hex_c8.Thm_ParetoTiers_corollary_2
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set ParetoTiers intervalIntegral

private lemma gcdf (T : TypeDist) {x : ℝ} (hx : x ∈ Icc T.lo T.hi) :
    T.G x = ∫ s in T.lo..x, T.g s := by simp [TypeDist.G,min_eq_left hx.2,max_eq_right hx.1]

private lemma strictG (T : TypeDist) : StrictMonoOn T.G (Icc T.lo T.hi) := by
  intro x hx y hy hxy
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [gcdf T hx,gcdf T hy, ← intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ hx) (hg _ _ hx hy)]
  exact lt_add_of_pos_right _ (intervalIntegral_pos_of_pos_on (hg _ _ hx hy)
    (fun z hz => T.g_pos z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩) hxy)

private lemma cutoff (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ t ∈ Ioo T.lo T.hi, T.G t = p := by
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  have hc : ContinuousOn T.G (Icc T.lo T.hi) := by
    apply ContinuousOn.congr _ (fun x hx => gcdf T hx)
    have hh := continuousOn_primitive_interval (μ := volume) (a := T.lo) (b := T.hi)
      (f := T.g) (by rw [uIcc_of_le T.lo_lt_hi.le]; exact T.g_cont.integrableOn_Icc)
    simpa [uIcc_of_le T.lo_lt_hi.le] using hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.lo_lt_hi.le hc (show p ∈ Icc (T.G T.lo) (T.G T.hi) by simpa [h₀,h₁] using Ioo_subset_Icc_self hp)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro e; rw [← e,h₀] at he; linarith [hp.1]),
    lt_of_le_of_ne ht.2 (by intro e; rw [e,h₁] at he; linarith [hp.2])⟩,he⟩

private lemma inverse_at (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    T.Ginv p ∈ Ioo T.lo T.hi ∧ T.G (T.Ginv p) = p := by
  obtain ⟨t,ht,he⟩ := cutoff T hp
  have h : T.Ginv p = t := by
    apply IsLeast.csInf_eq
    refine ⟨⟨Ioo_subset_Icc_self ht,he.ge⟩,?_⟩
    intro x hx
    by_contra! hh
    exact (not_lt_of_ge (he ▸ hx.2)) (strictG T hx.1 (Ioo_subset_Icc_self ht) hh)
  simpa [h] using And.intro ht he

private lemma cutoffs (T : TypeDist) :
    0 < T.Ginv (1 / 3) ∧ T.Ginv (1 / 3) < T.Ginv (1 - 1 / 3) := by
  obtain ⟨ha,hea⟩ := inverse_at T (p := 1/3) (by constructor <;> norm_num)
  obtain ⟨hb,heb⟩ := inverse_at T (p := 1-1/3) (by constructor <;> norm_num)
  refine ⟨T.lo_nonneg.trans_lt ha.1,?_⟩
  by_contra! h
  have := T.G_mono h
  rw [hea,heb] at this
  norm_num at this

private lemma mean_le (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕) (F : Measure ℝ) (hF : F ∈ 𝓕) :
    mean F ≤ equityQ 𝓕 := by
  unfold equityQ
  apply le_csSup (s := mean '' 𝓕) _ (Set.mem_image_of_mem mean hF)
  refine ⟨1,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hd := h𝓕.1 μ hμ
  letI := hd.1
  have ha : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := hd.2
  have hi : Integrable (fun x : ℝ => x) μ := Integrable.of_bound measurable_id.aestronglyMeasurable 1 (ha.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  simpa [mean] using integral_mono_ae hi (integrable_const (1:ℝ)) (ha.mono fun x hx => hx.2)

theorem solution (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA1 : Axiom1 𝓕) (hA3 : Axiom3 𝓕) :
    ∃ F : Measure ℝ, numTiers F = 3 ∧ IsStrictParetoImprovement T 𝓕 F := by
  let a := T.Ginv (1/3)
  let b := T.Ginv (1-1/3)
  obtain ⟨ha,hab⟩ : 0 < a ∧ a < b := cutoffs T
  have hb := ha.trans hab
  let ε := (b-a)/(2*(2*b+a))
  have hd : 0 < 2*(2*b+a) := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) hd
  have hε' : ε * (2*(2*b+a)) = b-a := div_mul_cancel₀ _ hd.ne'
  have hε2 : ε < 1/2 := (div_lt_iff₀ hd).2 (by linarith)
  let q := equityQ 𝓕
  obtain ⟨F,hF,hu,hr⟩ := hA3 ε hε
  let u := upside F q
  let d := q - mean F
  have hpos : 0 < u := hu
  have hcost : d ≤ ε*u := (div_le_iff₀ hpos).1 hr
  have hd0 : 0 ≤ d := sub_nonneg.mpr (mean_le _ h𝓕 _ hF)
  have hsmall : 2*d < u := by nlinarith [mul_lt_mul_of_pos_right hε2 hpos]
  have hq : q ∈ Icc (0:ℝ) 1 := by
    have h := (h𝓕.1 _ h𝓕.2).2
    by_contra hn
    simpa [Measure.dirac_apply' _ measurableSet_Icc.compl, q, Set.indicator_of_mem (Set.mem_compl hn)] using h
  let L := mean F - u
  let H := 2*mean F + u-q
  let w := ENNReal.ofReal (1/3)
  let D := w • Measure.dirac L + w • Measure.dirac q + w • Measure.dirac H
  obtain ⟨hmpc,h3⟩ := equal_thirds_contraction F (h𝓕.1 F hF) q hq (sub_nonneg.mp hd0) hsmall
  have hl : q-L = d+u := by dsimp [L,d]; ring
  have hh : H-q = u-2*d := by dsimp [H,d]; ring
  have hL : L < q := by linarith
  have hH : q < H := by linarith
  refine ⟨D,h3,(corollary_2 T 𝓕 h𝓕 D (hA1 F hF D hmpc) L H (1/3) (1/3)
    hL hH (by norm_num) (by norm_num) (by norm_num) ?_).2 ?_⟩
  · dsimp [D,w,q]; norm_num
  · change (1/3:ℝ)/(1/3) * (a/b) < (H-q)/(q-L)
    rw [hl,hh]
    norm_num
    rw [div_lt_div_iff₀ hb (by positivity : 0 < d+u)]
    have hcost' := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 2*b+a)
    have heq : (2*b+a)*(ε*u) = (b-a)*u/2 := by linear_combination u/2 * hε'
    rw [heq] at hcost'
    nlinarith [mul_pos (sub_pos.mpr hab) hpos]
