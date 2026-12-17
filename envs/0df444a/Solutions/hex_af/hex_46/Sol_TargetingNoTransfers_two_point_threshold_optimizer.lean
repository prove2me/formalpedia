-- Prove2me | solution 1 for TargetingNoTransfers.two_point_threshold_optimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:53.412003+00:00
-- url     : https://prove2.me/submissions/058a04f5-661a-4490-b21f-af0cc4319289

import Theorems.hex_2c.hex_61.Thm_TargetingNoTransfers_threshold_price_bound
import Theorems.hex_4d.hex_f3.Thm_TargetingNoTransfers_threshold_supply_slopes
import Theorems.hex_cf.hex_a7.Thm_TargetingNoTransfers_threshold_welfare_accounts
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
open MeasureTheory TargetingNoTransfers
open scoped MeasureTheory

private lemma simplex_meas : MeasurableSet (simplex 2) := by
  change MeasurableSet ({x : Pt 2 | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
  apply MeasurableSet.inter
  · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

private lemma on_simplex (P : Primitives 2) : ∀ᵐ θ ∂P.G, θ ∈ simplex 2 :=
  (ae_restrict_mem simplex_meas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma prob_law (P : Primitives 2) (hP : P.Standing) : IsProbabilityMeasure P.G := by
  have h := hP.2.2.1
  have hi : Integrable P.g ((volH 2).restrict (simplex 2)) := by
    by_contra hn
    have := integral_undef hn
    linarith [h.1]
  constructor
  rw [Primitives.G, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.2.1.mono fun _ hx => hx.le), h.1, ENNReal.ofReal_one]

private lemma no_tie (P : Primitives 2) (t : ℝ) : ∀ᵐ θ ∂P.G, θ 1 ≠ t := by
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_iff.mpr
  rw [Measure.restrict_apply (by simpa using measurableSet_eq_fun (by fun_prop : Measurable (fun θ : Pt 2 => θ 1)) (measurable_const (a := t)))]
  have sub : {x : Pt 2 | ¬ x 1 ≠ t} ∩ simplex 2 ⊆ {mk ![1-t,t]} := by
    rintro θ ⟨hc, ht⟩
    have h1 : θ 1 = t := not_not.mp hc
    have hh := ht.2
    rw [Fin.sum_univ_two,h1] at hh
    apply Set.mem_singleton_iff.mpr
    ext i; fin_cases i <;> simp [mk,h1] <;> linarith
  apply measure_mono_null sub
  haveI := Measure.nullSingletonClass_hausdorff (Pt 2) (by norm_num : (0:ℝ)<1)
  simp [volH,hausdorffNorm]

private lemma band_pos (P : Primitives 2) (hP : P.Standing) (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < P.G {θ | a ≤ θ 1 ∧ θ 1 ≤ b} := by
  let m := (volH 2).restrict (simplex 2)
  have hg := hP.2.2.1
  have hac : m ≪ P.G := withDensity_absolutelyContinuous' hg.2.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (hg.2.1.mono fun θ ht => (ENNReal.ofReal_pos.mpr ht).ne')
  apply pos_iff_ne_zero.mpr
  intro h
  have hzero := hac h
  change ((volH 2).restrict (simplex 2)) _ = 0 at hzero
  have hm : MeasurableSet {θ : Pt 2 | a ≤ θ 1 ∧ θ 1 ≤ b} := by
    change MeasurableSet ({θ : Pt 2 | a ≤ θ 1} ∩ {θ : Pt 2 | θ 1 ≤ b})
    apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
  rw [Measure.restrict_apply hm] at hzero
  let v (t : ℝ) : Pt 2 := mk ![1-t,t]
  have sub : segment ℝ (v a) (v b) ⊆ {θ : Pt 2 | a ≤ θ 1 ∧ θ 1 ≤ b} ∩ simplex 2 := by
    rintro θ ⟨c,d,hc,hd,he,rfl⟩
    have ha1 := hab.le.trans hb
    have c0 : 0 ≤ c*(1-a)+d*(1-b) := by positivity
    have hlow : a ≤ c*a+d*b := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hab.le), congrArg (· * a) he]
    have hupp : c*a+d*b ≤ b := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hab.le), congrArg (· * b) he]
    constructor
    · exact ⟨hlow,hupp⟩
    · constructor
      · intro i; fin_cases i
        · exact c0
        · exact ha.trans hlow
      · simp [v,mk,Fin.sum_univ_two]; linarith
  have hseg := measure_mono_null sub hzero
  have hne : v a ≠ v b := fun e => hab.ne (congrArg (fun x : Pt 2 => x 1) e)
  simpa [volH,hausdorffNorm,Measure.smul_apply,hne, Metric.measure_ball_pos volume _ (by norm_num : (0:ℝ)<1) |>.ne'] using hseg

private lemma threshold_int (P : Primitives 2) (z : ℝ) (i : Fin 2) :
    ∫ θ, thresholdRule z θ i ∂P.G = phi2 P z i := by
  fin_cases i
  · let S := {θ : Pt 2 | θ 1 ≤ z}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => z) θ ∂P.G := by
        apply integral_congr_ae
        filter_upwards [no_tie P z] with θ ht
        by_cases hz : θ 1 < z
        · simp [S,thresholdRule,hz,mk,Set.indicator,hz.le]
        · have h := lt_of_le_of_ne (le_of_not_gt hz) (Ne.symm ht)
          simp [S,thresholdRule,hz,mk,Set.indicator,h.not_ge]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]
  · let S := {θ : Pt 2 | z ≤ θ 1}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => 1-z) θ ∂P.G := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro θ
        by_cases hz : θ 1 < z <;> simp [S,thresholdRule,hz,Set.indicator,mk,not_le.mpr, *]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]

private noncomputable def leftMass (P : Primitives 2) (z : ℝ) := P.G.real {θ | θ 1 ≤ z}
private noncomputable def rightMass (P : Primitives 2) (z : ℝ) := P.G.real {θ | z ≤ θ 1}

private lemma mass_sum (P : Primitives 2) [IsProbabilityMeasure P.G] (z : ℝ) :
    leftMass P z + rightMass P z = 1 := by
  let A := {θ : Pt 2 | θ 1 ≤ z}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  have he : Aᶜ =ᵐ[P.G] {θ | z ≤ θ 1} := (no_tie P z).mono fun θ ht => by
    apply propext
    change ¬ θ 1 ≤ z ↔ z ≤ θ 1
    grind
  have hh := measureReal_add_measureReal_compl (μ := P.G) hm
  calc
    _ = P.G.real A + P.G.real Aᶜ := congrArg (P.G.real A + ·) (measureReal_congr he).symm
    _ = 1 := hh.trans probReal_univ

private lemma phi_ends (P : Primitives 2) [IsProbabilityMeasure P.G] :
    phi2 P 0 = mk ![0,1] ∧ phi2 P 1 = mk ![1,0] := by
  have H (θ : Pt 2) (ht : θ ∈ simplex 2) : θ 1 ≤ 1 :=
    ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ 1)
  have h0 : {θ : Pt 2 | 0 ≤ θ 1} =ᵐ[P.G] Set.univ := (on_simplex P).mono fun θ ht => propext ⟨fun _ => True.intro, fun _ => ht.1 1⟩
  have h1 : {θ : Pt 2 | θ 1 ≤ 1} =ᵐ[P.G] Set.univ := (on_simplex P).mono fun θ ht => propext ⟨fun _ => True.intro,fun _ => H θ ht⟩
  constructor <;> ext i <;> fin_cases i <;> simp [phi2,mk,measure_congr h0,measure_congr h1]

private lemma masses_pos (P : Primitives 2) (hP : P.Standing) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < leftMass P z ∧ 0 < rightMass P z := by
  letI := prob_law P hP
  constructor <;> apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  · exact ((band_pos P hP 0 z le_rfl hz'.le hz).trans_le (measure_mono fun θ ht => ht.2)).ne'
  · exact ((band_pos P hP z 1 hz.le le_rfl hz').trans_le (measure_mono fun θ ht => ht.1)).ne'

private lemma phi_cont (P : Primitives 2) (hP : P.Standing) (i : Fin 2) :
    ContinuousOn (fun z => phi2 P z i) (Set.Icc 0 1) := by
  letI := prob_law P hP
  simp_rw [← threshold_int]
  intro z hz
  apply continuousWithinAt_of_dominated (bound := fun _ => (1:ℝ))
  · apply Filter.Eventually.of_forall
    intro t
    have eq (θ : Pt 2) : thresholdRule t θ i = if θ 1 < t then (mk ![t,0] : Pt 2) i else (mk ![0,1-t] : Pt 2) i := by
      by_cases h : θ 1 < t <;> simp [thresholdRule,h]
    simp_rw [eq]
    exact (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Set.Icc (0:ℝ) 1)] with t ht
    apply Filter.Eventually.of_forall; intro θ
    by_cases h : θ 1 < t <;> fin_cases i <;> simp [thresholdRule,h,mk,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2),ht.1,ht.2]
  · exact integrable_const _
  · filter_upwards [no_tie P z] with θ ht
    rcases lt_or_gt_of_ne ht with hh|hh
    · apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.congr_of_eventuallyEq (f := fun t : ℝ => (mk ![t,0] : Pt 2) i)
      · fin_cases i <;> simp [mk] <;> fun_prop
      · filter_upwards [lt_mem_nhds hh] with t h; simp [thresholdRule,h]
    · apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.congr_of_eventuallyEq (f := fun t : ℝ => (mk ![0,1-t] : Pt 2) i)
      · fin_cases i <;> simp [mk] <;> fun_prop
      · filter_upwards [gt_mem_nhds hh] with t h; simp [thresholdRule,h.not_gt]

private lemma w_cont (P : Primitives 2) (hP : P.Standing) :
    ContinuousOn (w2 P) (Set.Icc 0 1) := by
  letI := prob_law P hP
  obtain ⟨_,_,_,_,hm,hn,⟨C,hC⟩,_⟩ := hP
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro z _; fun_prop
  · intro z hz
    filter_upwards [on_simplex P] with θ ht
    have h0 := ht.1 0
    have h1 := ht.1 1
    have he := ht.2
    rw [Fin.sum_univ_two] at he
    have hu : max (z*θ 0) ((1-z)*θ 1) ≤ 1 :=
      max_le ((mul_le_of_le_one_left h0 hz.2).trans (by linarith))
        ((mul_le_of_le_one_left h1 (by linarith [hz.1])).trans (by linarith))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) ((mul_nonneg hz.1 h0).trans (le_max_left _ _)))]
    exact (mul_le_of_le_one_right (hn _ ht) hu).trans (hC _ ht)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun _ => by fun_prop

private def weight (P : Primitives 2) (z : ℝ) (θ : Pt 2) :=
  P.lam θ * max (z*θ 0) ((1-z)*θ 1)
private lemma int_weight (P : Primitives 2) (hP : P.Standing) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    Integrable (weight P z) P.G := by
  letI := prob_law P hP
  obtain ⟨_,_,_,_,hm,hn,⟨C,hC⟩,_⟩ := hP
  apply Integrable.of_bound (by unfold weight; fun_prop) C
  filter_upwards [on_simplex P] with θ ht
  have h0 := ht.1 0
  have h1 := ht.1 1
  have he := ht.2
  rw [Fin.sum_univ_two] at he
  have hu : max (z*θ 0) ((1-z)*θ 1) ≤ 1 :=
    max_le ((mul_le_of_le_one_left h0 hz.2).trans (by linarith))
      ((mul_le_of_le_one_left h1 (by linarith [hz.1])).trans (by linarith))
  rw [weight,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) ((mul_nonneg hz.1 h0).trans (le_max_left _ _)))]
  exact (mul_le_of_le_one_right (hn _ ht) hu).trans (hC _ ht)

private lemma end_values (P : Primitives 2) (hP : P.Standing) :
    0 < w2 P 0 ∧ 0 < w2 P 1 ∧ ∀ z ∈ Set.Icc (0:ℝ) 1,
      (1-z)*w2 P 0 ≤ w2 P z ∧ z*w2 P 1 ≤ w2 P z := by
  letI := prob_law P hP
  have h0 (θ) (ht : θ ∈ simplex 2) : weight P 0 θ = P.lam θ * θ 1 := by simp [weight,ht.1]
  have h1 (θ) (ht : θ ∈ simplex 2) : weight P 1 θ = P.lam θ * θ 0 := by simp [weight,ht.1]
  have valpos (z : ℝ) (hz : z ∈ Set.Icc 0 1) (i : Fin 2)
      (he : ∀ θ ∈ simplex 2, weight P z θ = P.lam θ * θ i) : 0 < w2 P z := by
    have hp : ∀ᵐ θ ∂P.G, 0 < weight P z θ := by
      filter_upwards [on_simplex P,hP.2.2.2.2.2.2.2,no_tie P 0,no_tie P 1] with θ ht hl hne0 hne1
      rw [he _ ht]
      apply mul_pos hl
      have hh := ht.2
      rw [Fin.sum_univ_two] at hh
      fin_cases i <;> simp at * <;> grind [ht.1 0, ht.1 1]
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) (int_weight P hP hz)).2
    have hs : Function.support (weight P z) =ᵐ[P.G] Set.univ := hp.mono fun θ ht => propext ⟨fun _ => True.intro,fun _ => ht.ne'⟩
    rw [measure_congr hs, measure_univ]; norm_num
  refine ⟨valpos 0 (by constructor <;> norm_num) 1 h0,valpos 1 (by constructor <;> norm_num) 0 h1,?_⟩
  intro z hz
  constructor
  · change (1-z)*(∫ θ, weight P 0 θ ∂P.G) ≤ _
    rw [← integral_const_mul]
    apply integral_mono_ae ((int_weight P hP (z := 0) (by constructor <;> norm_num)).const_mul _) (int_weight P hP hz)
    filter_upwards [on_simplex P] with θ ht
    rw [h0 θ ht,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hP.2.2.2.2.2.1 θ ht)
  · change z*(∫ θ, weight P 1 θ ∂P.G) ≤ _
    rw [← integral_const_mul]
    apply integral_mono_ae ((int_weight P hP (z := 1) (by constructor <;> norm_num)).const_mul _) (int_weight P hP hz)
    filter_upwards [on_simplex P] with θ ht
    rw [h1 θ ht,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hP.2.2.2.2.2.1 θ ht)

private lemma strict_ends (P : Primitives 2) (hP : P.Standing) (c : Pt 2)
    (hc : ∀ z ∈ Set.Icc (0:ℝ) 1, w2 P z ≤ dot c (phi2 P z)) :
    w2 P 0 < c 1 ∧ w2 P 1 < c 0 := by
  letI := prob_law P hP
  obtain ⟨h0,h1,hw⟩ := end_values P hP
  obtain ⟨e0,e1⟩ := phi_ends P
  have p0 := hc 0 (by constructor <;> norm_num)
  have p1 := hc 1 (by constructor <;> norm_num)
  rw [e0] at p0
  rw [e1] at p1
  simp [dot,Fin.sum_univ_two,mk] at p0 p1
  have cA := h1.trans_le p1
  have cB := h0.trans_le p0
  let t := c 1/(c 0+c 1)
  have hsum := add_pos cA cB
  have ht : 0 < t := div_pos cB hsum
  have ht1 : t < 1 := (div_lt_one hsum).2 (by linarith)
  have mid : t*(c 0+c 1) = c 1 := div_mul_cancel₀ _ hsum.ne'
  have price (z : ℝ) (hz : z ∈ Set.Icc 0 1) := hc z hz
  simp only [dot,Fin.sum_univ_two] at price
  change ∀ z : ℝ, z ∈ Set.Icc 0 1 → w2 P z ≤ c 0*(z*leftMass P z)+c 1*((1-z)*rightMass P z) at price
  constructor
  · let z := t/2
    have hz : 0 < z := by dsimp [z]; positivity
    have hz1 : z < 1 := by dsimp [z]; linarith
    have h := (hw z ⟨hz.le,hz1.le⟩).1.trans (price z ⟨hz.le,hz1.le⟩)
    have hF := (masses_pos P hP hz hz1).1
    have m := mass_sum P z
    have hco : c 0*z < c 1*(1-z) := by dsimp [z]; linarith
    rw [show rightMass P z = 1-leftMass P z by linarith] at h
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hz1)).mp
    nlinarith [mul_lt_mul_of_pos_right hco hF]
  · let z := (1+t)/2
    have hz : 0 < z := by dsimp [z]; positivity
    have hz1 : z < 1 := by dsimp [z]; linarith
    have h := (hw z ⟨hz.le,hz1.le⟩).2.trans (price z ⟨hz.le,hz1.le⟩)
    have hF := (masses_pos P hP hz hz1).2
    have m := mass_sum P z
    have hco : c 1*(1-z) < c 0*z := by dsimp [z]; linarith
    rw [show leftMass P z = 1-rightMass P z by linarith] at h
    apply (mul_lt_mul_iff_right₀ hz).mp
    nlinarith [mul_lt_mul_of_pos_right hco hF]

open Set

private abbrev I := unitInterval

private lemma chord (p u : I → ℝ) (hp : Continuous p) (hu : Continuous u) (t : I)
    (hl : p 0 < p t) (hr : p t < p 1) :
    ∃ H k : ℝ, (∀ z, u z ≤ H + k*(p z-p t)) ∧
      ∃ a b : I, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
        w*p a+(1-w)*p b=p t ∧ w*u a+(1-w)*u b=H := by
  let cost (v : I × I × I) := (v.1 : ℝ) * p v.2.1 + (1-v.1 : ℝ)*p v.2.2
  let gain (v : I × I × I) := (v.1 : ℝ) * u v.2.1 + (1-v.1 : ℝ)*u v.2.2
  let S := {v | cost v = p t}
  have hcomp : IsCompact S := (isClosed_eq (by dsimp [cost]; fun_prop) continuous_const).isCompact
  have hne : S.Nonempty := ⟨(1,t,t),by simp [S,cost]⟩
  obtain ⟨v,hv,hmax⟩ := hcomp.exists_isMaxOn (f := gain) hne (by dsimp [gain]; fun_prop)
  let H := gain v
  have test (a b : I) (w : ℝ) (hw : w ∈ Icc 0 1) (h : w*p a+(1-w)*p b=p t) :
      w*u a+(1-w)*u b ≤ H :=
    (isMaxOn_iff.mp hmax) (⟨w,hw⟩,a,b) h
  have bound (a b : I) (ha : p a < p t) (hb : p t < p b) :
      (u b-H)/(p b-p t) ≤ (u a-H)/(p a-p t) := by
    let w := (p b-p t)/(p b-p a)
    have hden := sub_pos.mpr (ha.trans hb)
    have hw : w*(p b-p a) = p b-p t := div_mul_cancel₀ _ hden.ne'
    have hwI : w ∈ Icc 0 1 := ⟨div_nonneg (by linarith) hden.le,
      (div_le_one hden).2 (by linarith)⟩
    have HH := test a b w hwI (by linarith)
    have mult := mul_le_mul_of_nonneg_right HH hden.le
    have foo : (u b-H)*(p t-p a) ≤ (H-u a)*(p b-p t) := by
      linear_combination mult - (u a-u b)*hw
    have eq : (u a-H)/(p a-p t) = (H-u a)/(p t-p a) := by rw [← neg_sub (H) (u a),← neg_sub (p t) (p a),neg_div_neg_eq]
    rw [eq,div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]; exact foo
  let slopes := (fun b => (u b-H)/(p b-p t)) '' {b | p t < p b}
  have hsne : slopes.Nonempty := ⟨_,1,hr,rfl⟩
  have bdd : BddAbove slopes := by
    refine ⟨(u 0-H)/(p 0-p t),?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact bound 0 b hl hb
  refine ⟨H,sSup slopes,?_,v.2.1,v.2.2,v.1,v.1.2.1,v.1.2.2,hv,rfl⟩
  intro z
  rcases lt_trichotomy (p z) (p t) with h | h | h
  · have hh : sSup slopes ≤ (u z-H)/(p z-p t) := by
      apply csSup_le hsne
      rintro _ ⟨b,hb,rfl⟩
      exact bound z b h hb
    have := (le_div_iff_of_neg (sub_neg.mpr h)).mp hh
    linarith
  · have hh := test z z 1 (by constructor <;> norm_num) (by simp [h])
    simpa [h] using hh
  · have hh : (u z-H)/(p z-p t) ≤ sSup slopes := le_csSup bdd ⟨z,h,rfl⟩
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    linarith

private lemma cutoff (q : Pt 2) (hq : ∀ i, 0 < q i) :
    theta0 q 1 = q 0 / (q 0 + q 1) := by
  simp [theta0,mk,Fin.sum_univ_two]
  field_simp [(hq 0).ne',(hq 1).ne']; ring

private lemma pure_eq (P : Primitives 2) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    x =ᵐ[P.G] fun θ => (q 0 + q 1) • thresholdRule (theta0 q 1) θ := by
  let t := theta0 q 1
  have hsum := add_pos (hx.1 0) (hx.1 1)
  have ht : t*(q 0+q 1) = q 0 := (eq_div_iff hsum.ne').mp (cutoff q hx.1)
  filter_upwards [on_simplex P,no_tie P t] with θ hθ hne
  obtain ⟨i,hi,ei⟩ := hx.2.1 θ hθ
  have htot := hθ.2
  rw [Fin.sum_univ_two] at htot
  have h0 : θ 0 = 1-θ 1 := by linarith
  change x θ = _ • thresholdRule t θ
  rw [ei]
  fin_cases i
  · have h := hi 1
    change θ 1*q 1 ≤ θ 0*q 0 at h
    rw [h0] at h
    have hlt : θ 1 < t := lt_of_le_of_ne ((le_div_iff₀ hsum).2 (by linarith) |>.trans_eq (cutoff q hx.1).symm) hne
    rw [thresholdRule,if_pos hlt]
    ext j; fin_cases j <;> simp [basisVec,mk] <;> linarith
  · have h := hi 0
    change θ 0*q 0 ≤ θ 1*q 1 at h
    rw [h0] at h
    have hge : t ≤ θ 1 := (cutoff q hx.1).trans_le ((div_le_iff₀ hsum).2 (by linarith))
    rw [thresholdRule,if_neg hge.not_gt]
    ext j; fin_cases j <;> simp [basisVec,mk] <;> linarith


private lemma clears (P : Primitives 2) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) (i : Fin 2) :
    P.s i = (q 0+q 1)*phi2 P (theta0 q 1) i := by
  rw [← (hx.2.2 i).2, ← threshold_int, ← integral_const_mul]
  exact integral_congr_ae ((pure_eq P q x hx).mono (fun θ h => congrArg (fun v : Pt 2 => v i) h))

theorem solution (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    ¬ IsOptimal1 P.G P.lam P.s x →
    ∃ a b ma mb : ℝ, 0 < a ∧ b < 1 ∧ a < theta0 q 1 ∧ theta0 q 1 < b ∧ 0 < ma ∧ 0 < mb ∧
      ma • phi2 P a + mb • phi2 P b = P.s ∧
      IsOptimal1 P.G P.lam P.s (fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ) := by
  classical
  intro hno
  letI := prob_law P hP
  have feasible : IsFeasible1 P.G P.s x := by
    refine ⟨?_, ?_, fun i => ⟨(hx.2.2 i).1, (hx.2.2 i).2.le⟩⟩
    · intro θ ht j
      obtain ⟨i,_,hi⟩ := hx.2.1 θ ht
      rw [hi]
      simp only [PiLp.smul_apply, basisVec, mk, WithLp.ofLp_toLp, smul_eq_mul]
      split <;> simp [(hx.1 i).le]
    · intro θ ht τ hτ
      obtain ⟨i,hi,ei⟩ := hx.2.1 θ ht
      obtain ⟨j,_,ej⟩ := hx.2.1 τ hτ
      rw [ei,ej]
      simpa [dot,basisVec,mk,mul_ite] using hi j
  obtain ⟨hpos,hslope,ht0,ht1,hratio⟩ := threshold_supply_slopes P hP q x hx
  obtain ⟨hw0,haccounts⟩ := threshold_welfare_accounts P hP q x hx
  let t : I := ⟨theta0 q 1,ht0.le,ht1.le⟩
  let F (z : I) := phi2 P z 0
  let G (z : I) := phi2 P z 1
  let D (z : I) := F z + G z
  let p (z : I) := F z / D z
  let u (z : I) := w2 P z / D z
  obtain ⟨e0,e1⟩ := phi_ends P
  have f0 : F 0 = 0 := congrArg (fun y : Pt 2 => y 0) e0
  have g0 : G 0 = 1 := congrArg (fun y : Pt 2 => y 1) e0
  have f1 : F 1 = 1 := congrArg (fun y : Pt 2 => y 0) e1
  have g1 : G 1 = 0 := congrArg (fun y : Pt 2 => y 1) e1
  have pos (z : I) (h0 : 0 < z) (h1 : z < 1) : 0 < F z ∧ 0 < G z :=
    ⟨mul_pos (show 0 < (z:ℝ) from h0) (masses_pos P hP h0 h1).1,hpos z h0 h1⟩
  have hD (z : I) : 0 < D z := by
    rcases eq_or_lt_of_le (unitInterval.nonneg z) with he | he
    · have : z = 0 := Subtype.ext he.symm; simp [D,this,f0,g0]
    rcases eq_or_lt_of_le (unitInterval.le_one z) with he'|he'
    · have : z = 1 := Subtype.ext he'; simp [D,this,f1,g1]
    exact add_pos (pos z he he').1 (pos z he he').2
  have cp : Continuous p := ((continuousOn_iff_continuous_domRestrict.mp (phi_cont P hP 0))).div
    (((continuousOn_iff_continuous_domRestrict.mp (phi_cont P hP 0))).add ((continuousOn_iff_continuous_domRestrict.mp (phi_cont P hP 1)))) (fun z => (hD z).ne')
  have cu : Continuous u := (continuousOn_iff_continuous_domRestrict.mp (w_cont P hP)).div
    (((continuousOn_iff_continuous_domRestrict.mp (phi_cont P hP 0))).add ((continuousOn_iff_continuous_domRestrict.mp (phi_cont P hP 1)))) (fun z => (hD z).ne')
  have hinc : StrictMono p := by
    intro a b hab
    apply (div_lt_div_iff₀ (hD a) (hD b)).2
    change F a*(F b+G b) < F b*(F a+G a)
    suffices F a*G b < F b*G a by linarith
    rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha|ha
    · have ea : a = 0 := Subtype.ext ha.symm
      subst a
      rw [f0,g0,zero_mul,mul_one]
      rcases eq_or_lt_of_le (unitInterval.le_one b) with hh|hh
      · have : b = 1 := Subtype.ext hh; simp [this,f1]
      exact (pos b hab hh).1
    rcases eq_or_lt_of_le (unitInterval.le_one b) with hb|hb
    · have eb : b = 1 := Subtype.ext hb
      subst b; rw [g1,f1,mul_zero,one_mul]; exact (pos a ha hab).2
    exact (div_lt_div_iff₀ (pos a ha (hab.trans hb)).2 (pos b (ha.trans hab) hb).2).mp
      (hslope a b ha hab hb)
  obtain ⟨H,k,hdual,a,b,w,hwn,hwle,hmean,hwin⟩ := chord p u cp cu t (hinc ht0) (hinc ht1)
  let c : Pt 2 := mk ![H+k*(1-p t), H-k*p t]
  have dual (z : I) : w2 P z ≤ dot c (phi2 P z) := by
    have hh := (div_le_iff₀ (hD z)).mp (hdual z)
    have hz : p z * D z = F z := div_mul_cancel₀ _ (hD z).ne'
    change w2 P z ≤ (H+k*(p z-p t))*D z at hh
    simp only [dot,Fin.sum_univ_two]
    change w2 P z ≤ (H+k*(1-p t))*F z+(H-k*p t)*G z
    dsimp only [D] at hz hh
    linear_combination hh + k*hz
  have hdual' (z : ℝ) (hz : z ∈ Icc 0 1) := dual (⟨z,hz⟩ : I)
  obtain ⟨c1,c0⟩ := strict_ends P hP c hdual'
  have cpos (i : Fin 2) : 0 ≤ c i := by
    obtain ⟨h0,h1,_⟩ := end_values P hP
    fin_cases i
    · exact (h1.trans c0).le
    · exact (h0.trans c1).le
  have bound := threshold_price_bound P hP c cpos hdual'
  let T := (q 0+q 1)*D t
  have hT : 0 < T := mul_pos (add_pos (hx.1 0) (hx.1 1)) (hD t)
  have s0 : T*p t = P.s 0 := by
    rw [clears P q x hx]
    dsimp [T,p]; field_simp [(hD t).ne']; rfl
  have s1 : T*(1-p t) = P.s 1 := by
    rw [clears P q x hx]
    dsimp [T,p]; field_simp [(hD t).ne']; dsimp [D,F,G]; ring
  have pure : objective1 P.G P.lam x = T*u t := by
    rw [hw0,clears P q x hx 0,mul_div_cancel_right₀ _ (pos t ht0 ht1).1.ne']
    dsimp [T,u]; field_simp [(hD t).ne']; rfl
  have cost : dot c P.s = T*H := by
    simp only [dot,Fin.sum_univ_two]
    rw [← s0,← s1]; change (H+k*(1-p t))*_ + (H-k*p t)*_ = _; ring
  have hbetter : u t < H := by
    by_contra! han
    apply hno
    refine ⟨feasible,fun y hy => (bound y hy).trans ?_⟩
    rw [cost,pure]; exact mul_le_mul_of_nonneg_left han hT.le
  have choosePair (a b : I) (w : ℝ) (hn : 0 ≤ w) (hle : w ≤ 1) (hab : a ≤ b)
      (hm : w*p a+(1-w)*p b=p t) (hg : w*u a+(1-w)*u b=H) :
      ∃ a b ma mb : ℝ, 0 < a ∧ b < 1 ∧ a < theta0 q 1 ∧ theta0 q 1 < b ∧ 0 < ma ∧ 0 < mb ∧
        ma • phi2 P a + mb • phi2 P b = P.s ∧
        IsOptimal1 P.G P.lam P.s (fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ) := by
    have hw : 0 < w ∧ w < 1 := by
      constructor
      · by_contra! hz; have : w=0 := le_antisymm hz hn
        subst w; simp only [zero_mul,sub_zero,one_mul,zero_add] at hm hg
        have := hinc.injective hm; subst b; linarith
      · by_contra! hz; have : w=1 := le_antisymm hle hz
        subst w; simp only [one_mul,sub_self,zero_mul,add_zero] at hm hg
        have := hinc.injective hm; subst a; linarith
    have hab' : a < b := by
      apply lt_of_le_of_ne hab
      rintro rfl
      have hx' := hinc.injective (show p a=p t by linarith)
      subst a; linarith
    have pat := hinc hab'
    have hat : a < t := hinc.lt_iff_lt.mp (by nlinarith [mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr pat)])
    have htb : t < b := hinc.lt_iff_lt.mp (by nlinarith [mul_pos hw.1 (sub_pos.mpr pat)])
    have contact (z : I) (hz : u z = H+k*(p z-p t)) : w2 P z = dot c (phi2 P z) := by
      have he : p z * D z = F z := div_mul_cancel₀ _ (hD z).ne'
      have hv := (div_eq_iff (hD z).ne').mp hz
      simp only [dot,Fin.sum_univ_two]
      change w2 P z = (H+k*(1-p t))*F z+(H-k*p t)*G z
      dsimp only [D] at he hv
      linear_combination hv + k*he
    have both : w*(H+k*(p a-p t)-u a)+(1-w)*(H+k*(p b-p t)-u b)=0 := by
      linear_combination k*hm - hg
    have hA := mul_nonneg hn (sub_nonneg.mpr (hdual a))
    have hB := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hdual b))
    have ca : u a = H+k*(p a-p t) := by
      apply le_antisymm (hdual a)
      by_contra! h; linarith only [both,hB,mul_pos hw.1 (sub_pos.mpr h)]
    have cb : u b = H+k*(p b-p t) := by
      apply le_antisymm (hdual b)
      by_contra! h; linarith only [both,hA,mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr h)]
    have ha0 : (0:I) < a := by
      rcases eq_or_lt_of_le (bot_le : (0:I) ≤ a) with he|he
      · subst a; have hh := contact 0 ca
        change w2 P 0 = dot c (phi2 P 0) at hh
        simp [e0,dot,mk,Fin.sum_univ_two] at hh; linarith
      exact he
    have hb1 : b < (1:I) := by
      rcases eq_or_lt_of_le (le_top : b ≤ (1:I)) with he|he
      · subst b; have hh := contact 1 cb
        change w2 P 1 = dot c (phi2 P 1) at hh
        simp [e1,dot,mk,Fin.sum_univ_two] at hh; linarith
      exact he
    let ma := T*w/D a
    let mb := T*(1-w)/D b
    have hma := div_pos (mul_pos hT hw.1) (hD a)
    have hmb := div_pos (mul_pos hT (sub_pos.mpr hw.2)) (hD b)
    have bal0 : ma*F a+mb*F b = P.s 0 := by
      rw [← s0,← hm]; dsimp only [ma,mb,p]; ring
    have bale : ma*D a+mb*D b=T := by
      dsimp only [ma,mb]; field_simp [(hD a).ne',(hD b).ne']; ring
    have clear : ma • phi2 P a + mb • phi2 P b = P.s := by
      ext i; fin_cases i
      · exact bal0
      · change ma*G a+mb*G b=P.s 1
        dsimp only [D] at bale
        linarith [s0,s1]
    obtain ⟨hf,hwf,_⟩ := haccounts a b ma mb ha0 hab' hb1 hma hmb clear
    refine ⟨a,b,ma,mb,ha0,hb1,hat,htb,hma,hmb,clear,hf,?_⟩
    intro y hy; apply (bound y hy).trans
    rw [cost,hwf,← hg]
    dsimp only [ma,mb,u]; apply le_of_eq; ring
  rcases le_total a b with hab|hba
  · exact choosePair a b w hwn hwle hab hmean hwin
  · apply choosePair b a (1-w) (by linarith) (by linarith) hba <;> linarith
