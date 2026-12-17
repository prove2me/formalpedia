-- Prove2me | solution 1 for TargetingNoTransfers.threshold_supply_slopes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:31.906729+00:00
-- url     : https://prove2.me/submissions/0da83478-464d-4cb4-9964-8fce08b3c6ff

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

private lemma clears (P : Primitives 2) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) (i : Fin 2) :
    P.s i = (q 0+q 1)*phi2 P (theta0 q 1) i := by
  rw [← (hx.2.2 i).2, ← threshold_int, ← integral_const_mul]
  exact integral_congr_ae ((pure_eq P q x hx).mono (fun θ h => congrArg (fun v : Pt 2 => v i) h))

theorem solution (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ z : ℝ, 0 < z → z < 1 → 0 < phi2 P z 1) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 → phi2 P a 0 / phi2 P a 1 < phi2 P b 0 / phi2 P b 1) ∧
    0 < theta0 q 1 ∧ theta0 q 1 < 1 ∧
    P.s 0 / P.s 1 = phi2 P (theta0 q 1) 0 / phi2 P (theta0 q 1) 1 := by
  letI := prob_law P hP
  let F (z : ℝ) := (P.G {θ | θ 1 ≤ z}).toReal
  let H (z : ℝ) := (P.G {θ | z ≤ θ 1}).toReal
  have hF (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) : 0 < F z := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((band_pos P hP 0 z le_rfl hz' hz).trans_le (measure_mono (fun θ ht => ht.2))).ne'
  have hH (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1) : 0 < H z := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((band_pos P hP z 1 hz le_rfl hz').trans_le (measure_mono (fun θ ht => ht.1))).ne'
  have hpos (z : ℝ) (hz : 0 < z) (hz' : z < 1) : 0 < phi2 P z 1 :=
    mul_pos (sub_pos.mpr hz') (hH z hz.le hz')
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro a b ha hab hb
    have hf := hF a ha (hab.trans hb).le
    have hh := hH b (ha.trans hab).le hb
    have fmono : F a ≤ F b := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun θ ht => ht.trans hab.le)
    have hmono : H b ≤ H a := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun θ ht => hab.le.trans ht)
    apply (div_lt_div_iff₀ (hpos a ha (hab.trans hb)) (hpos b (ha.trans hab) hb)).2
    change (a * F a) * ((1-b) * H b) < (b * F b) * ((1-a) * H a)
    have hn : a * F a < b * F b :=
      (mul_lt_mul_of_pos_right hab hf).trans_le (mul_le_mul_of_nonneg_left fmono (ha.trans hab).le)
    have hd : (1-b)*H b ≤ (1-a)*H a :=
      mul_le_mul (by linarith) hmono hh.le (by linarith)
    exact (mul_lt_mul_of_pos_right hn (mul_pos (sub_pos.mpr hb) hh)).trans_le
      (mul_le_mul_of_nonneg_left hd (mul_nonneg (ha.trans hab).le (hf.le.trans fmono)))
  · rw [cutoff q hx.1]; exact div_pos (hx.1 0) (add_pos (hx.1 0) (hx.1 1))
  · rw [cutoff q hx.1, div_lt_one (add_pos (hx.1 0) (hx.1 1))]; linarith [hx.1 1]
  · rw [clears P q x hx 0, clears P q x hx 1, mul_div_mul_left _ _ (add_pos (hx.1 0) (hx.1 1)).ne']
