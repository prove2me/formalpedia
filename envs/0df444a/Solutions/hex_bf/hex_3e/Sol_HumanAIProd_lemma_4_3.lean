-- Prove2me | solution 1 for HumanAIProd.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:57:00.156958+00:00
-- url     : https://prove2.me/submissions/7ef638d0-7e6e-4027-910d-15e7c01d731a

import Mathlib
import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

open HumanAIProd Set Filter MDPFinance.FinancialMarkets

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma firstOrder (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x) (hd : Continuous d)
    (hm : StrictAntiOn d (Ici 0)) {R : ℝ} (hR : 0 ≤ R) (hr : d R < 0) :
    0 ≤ largestMaximizer f ∧ largestMaximizer f ≤ R ∧ d (largestMaximizer f) ≤ 0 ∧
      (0 < largestMaximizer f → d (largestMaximizer f) = 0) := by
  obtain ⟨x,hx,h0,he⟩ : ∃ x ∈ Icc (0:ℝ) R, d x ≤ 0 ∧ (0 < x → d x = 0) := by
    by_cases h : d 0 ≤ 0
    · exact ⟨0, ⟨le_rfl,hR⟩,h,fun hl => (lt_irrefl _ hl).elim⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hR hd.continuousOn (show 0 ∈ Icc (d R) (d 0) from
      ⟨hr.le, (not_le.mp h).le⟩)
    exact ⟨x,hx,hx'.le,fun _ => hx'⟩
  have diff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have down : StrictAntiOn f (Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Ici,mem_Ioi] at hy
    rw [(hf y).deriv]
    exact (hm hx.1 (hx.1.trans hy.le) hy).trans_le h0
  have up : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(hf y).deriv, ← he (hy.1.trans hy.2)]
    exact hm hy.1.le hx.1 hy.2
  have eq : largestMaximizer f = x := by
    refine identify f x hx.1 ?_ (fun y hy => down (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy)
    intro y hy
    rcases le_total y x with h | h
    · exact up.monotoneOn ⟨hy,h⟩ ⟨hx.1,le_rfl⟩ h
    · exact down.antitoneOn (mem_Ici.mpr le_rfl) h h
  rw [eq]
  exact ⟨hx.1,hx.2,h0,he⟩

private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma implicitSlope {u e P R : ℝ → ℝ} {a U B C : ℝ}
    (hu : HasDerivAt u U a) (he : ContinuousAt e a)
    (hp : HasDerivAt P B (e a+u a)) (hr : HasDerivAt R C (e a))
    (hf : ∀ᶠ t in nhds a, P (e t+u t) + R (e t) = 0) (hn : B+C ≠ 0) :
    HasDerivAt e (-B*U/(B+C)) a := by
  let b := fun t => dslope P (e a+u a) (e t+u t)
  let c := fun t => dslope R (e a) (e t)
  have hb : Tendsto b (nhds a) (nhds B) := by
    have ht := (continuousAt_dslope_same.2 hp.differentiableAt).tendsto.comp (he.add hu.continuousAt).tendsto
    simpa only [dslope_same,hp.deriv] using! ht
  have hc : Tendsto c (nhds a) (nhds C) := by
    have ht := (continuousAt_dslope_same.2 hr.differentiableAt).tendsto.comp he.tendsto
    simpa only [dslope_same,hr.deriv] using! ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hb' := hb.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))
  have hc' := hc.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))
  apply ((hb'.neg.mul hu.tendsto_slope).div (hb'.add hc') hn).congr'
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,(hb'.add hc').eventually (isOpen_ne.mem_nhds hn),
    self_mem_nhdsWithin] with y hy hne hya
  have hy' : y-a ≠ 0 := sub_ne_zero.mpr (show y ≠ a from hya)
  change b y+c y ≠ 0 at hne
  have h1 : ((e y+u y)-(e a+u a))*b y = P (e y+u y)-P (e a+u a) :=
    sub_smul_dslope P (e a+u a) (e y+u y)
  have h2 : (e y-e a)*c y = R (e y)-R (e a) := sub_smul_dslope R (e a) (e y)
  change -b y * slope u a y / (b y + c y) = slope e a y
  rw [slope_def_field,slope_def_field]
  field_simp
  linarith only [h1,h2,hf.self_of_nhds,hy]

private lemma responseContinuity {e u P R : ℝ → ℝ} {a : ℝ} (hu : ContinuousAt u a)
    (hp : StrictAntiOn P (Ici 0)) (hr : StrictAntiOn R (Ici 0))
    (hf : ∀ᶠ t in nhds a, 0 ≤ e t ∧ 0 ≤ e t+u t ∧ P (e t+u t)+R (e t)=0) :
    ContinuousAt e a := by
  obtain ⟨h0,h1,h2⟩ := hf.self_of_nhds
  have aux : ∀ᶠ y in nhds a, |e y-e a| ≤ |u y-u a| := by
    filter_upwards [hf] with y hy
    obtain ⟨hy0,hy1,hy2⟩ := hy
    have h := le_abs_self (u y-u a)
    have h' := neg_le_abs (u y-u a)
    rw [abs_le]
    constructor
    · by_contra! hn
      linarith only [h2,hy2,hp hy1 h1 (by linarith),hr hy0 h0 (by linarith [abs_nonneg (u y-u a)])]
    · by_contra! hn
      linarith only [h2,hy2,hp h1 hy1 (by linarith),hr h0 hy0 (by linarith [abs_nonneg (u y-u a)])]
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (aux.and (hu.eventually (Metric.ball_mem_nhds _ hε)))
  refine ⟨δ,hδ,fun {y} hy => ?_⟩
  rw [Real.dist_eq]
  exact (hd hy).1.trans_lt (by rw [← Real.dist_eq]; exact (hd hy).2)

private lemma linFO {p : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {γ s q : ℝ} (hp : IsProductionFn p γ)
    (hsc : StrictConcaveOn ℝ (Ici 0) p) (hh : IsInteraction h) (hs : 0 ≤ s)
    (hq : 0 < q) (hq' : q < 1) (a : ℝ) (ha : 0 ≤ a) :
    let e := effort p h γ s a q
    let P := fun t => q*deriv p t
    let R := fun t => (1-q)*deriv p (t+h s 0)-γ
    0 ≤ e ∧ (γ < margBenefit p h s a q → 0 < e ∧ P (e+h s a)+R e=0) ∧
      (margBenefit p h s a q < γ → e = 0) := by
  intro e P R
  have h1 := hh.nonneg _ _ hs ha
  have h2 := hh.nonneg s 0 hs le_rfl
  have anti := hsc.strictAntiOn_deriv (fun t _ => hp.diff t)
  have dec : StrictAntiOn (fun t => P (t+h s a)+R t) (Ici 0) := by
    intro x hx y hy hxy
    exact add_lt_add (mul_lt_mul_of_pos_left (anti (add_nonneg hx h1) (add_nonneg hy h1)
      (by linarith)) hq) (sub_lt_sub_right (mul_lt_mul_of_pos_left (anti (add_nonneg hx h2)
        (add_nonneg hy h2) (by linarith)) (sub_pos.2 hq')) _)
  obtain ⟨t,ht,ht'⟩ := ((growthTail hp 0 (p 0)).and (eventually_gt_atTop 0)).exists
  rw [add_zero] at ht
  have hl := hp.concave.deriv_le_slope (mem_Ici.mpr le_rfl) ht'.le ht' (hp.diff t)
  rw [slope_def_field,sub_zero] at hl
  have hl' : deriv p t < γ := hl.trans_lt ((div_lt_iff₀ ht').2 (by linarith))
  have neg : P (t+h s a) + R t < 0 := by
    have h3 := anti.antitoneOn ht'.le (add_nonneg ht'.le h1) (by linarith)
    have h4 := anti.antitoneOn ht'.le (add_nonneg ht'.le h2) (by linarith)
    unfold P R
    linarith only [hl',mul_le_mul_of_nonneg_left h3 hq.le,mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hq'.le)]
  have F := firstOrder (fun z => q*p (z+h s a)+(1-q)*p (z+h s 0)-γ*z)
    (fun t => P (t+h s a)+R t) (by
      intro x
      have pd (u : ℝ) : HasDerivAt (fun z => p (z+u)) (deriv p (x+u)) x := by
        simpa [Function.comp_def] using! ((hp.diff (x+u)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const u))
      convert! (((pd (h s a)).const_mul q).add ((pd (h s 0)).const_mul (1-q))).sub
        ((hasDerivAt_id' x).const_mul γ) using 1
      unfold P R
      ring) (by unfold P R; have hc := hp.diff2.continuous; fun_prop) dec ht'.le neg
  change 0 ≤ e ∧ e ≤ t ∧ P (e+h s a)+R e ≤ 0 ∧ (0 < e → P (e+h s a)+R e=0) at F
  have he : P (0+h s a)+R 0 = margBenefit p h s a q-γ := by unfold P R margBenefit; simp; ring
  refine ⟨F.1,?_,?_⟩
  · intro h
    have hpos : 0 < e := by
      rcases F.1.eq_or_lt with hl|hl
      · rw [hl] at he
        linarith [F.2.2.1]
      exact hl
    exact ⟨hpos,F.2.2.2 hpos⟩
  · intro hlow
    rcases F.1.eq_or_lt with hl|hl
    · exact hl.symm
    have h' : P (e+h s a)+R e < P (0+h s a)+R 0 := dec (mem_Ici.mpr le_rfl) F.1 hl
    linarith [F.2.2.2 hl]

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hh : IsInteraction h) (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ) (ha : 0 < abar)
    (hq0 : 0 < q) (hq1 : q < 1) (hha : 0 < deriv (h s) abar) :
    (γ < margBenefit p h s abar q → Dsec p h γ s abar q ≠ 0 →
        ∃ d : ℝ, HasDerivAt (fun b => pstar p h γ s b q) d abar ∧
          SignType.sign d =
            SignType.sign (-(arrowPrattCoefficient p (effort p h γ s abar q + h s abar) -
              arrowPrattCoefficient p (effort p h γ s abar q + h s 0)))) ∧
      (margBenefit p h s abar q < γ →
        ∃ d : ℝ, HasDerivAt (fun b => pstar p h γ s b q) d abar ∧ SignType.sign d = 1) := by
  let e := fun b => effort p h γ s b q
  let v := h s 0
  let u := h s abar
  let P := fun t => q * deriv p t
  let R := fun t => (1-q)*deriv p (t+v)-γ
  have h0 := hh.nonneg s 0 hs le_rfl
  have hu := hh.nonneg s abar hs ha.le
  have spec := linFO hp hsc hh hs hq0 hq1
  have cont : Continuous (fun b => margBenefit p h s b q) := by
    unfold margBenefit
    have h1 := hp.diff2.continuous
    have h2 := (hh.diff_a s).continuous
    fun_prop
  have anti := hsc.strictAntiOn_deriv (fun t _ => hp.diff t)
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 < deriv p x := by
    have hy : x < x+1 := by linarith
    have h' := hsc.slope_lt_of_hasDerivAt hx (hx.trans hy.le) hy (hp.diff x).hasDerivAt
    rw [slope_def_field] at h'
    exact lt_of_le_of_lt (div_nonneg (sub_nonneg.2 (hp.mono hx (hx.trans hy.le) hy.le)) (sub_nonneg.2 hy.le)) h'
  have hd := (hh.diff_a s abar).hasDerivAt
  constructor
  · intro hm hn
    have hf : ∀ᶠ t in nhds abar, 0 ≤ e t ∧ 0 ≤ e t + h s t ∧ P (e t+h s t)+R (e t)=0 := by
      filter_upwards [lt_mem_nhds ha,cont.continuousAt.eventually (lt_mem_nhds hm)] with t ht ht'
      have h := (spec t (show 0 < t from ht).le).2.1 ht'
      exact ⟨h.1.le,add_nonneg h.1.le (hh.nonneg s t hs (show 0 < t from ht).le),h.2⟩
    have hc := responseContinuity hd.continuousAt (P:=P) (R:=R)
      (fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (anti hx hy hxy) hq0)
      (fun _ hx _ hy hxy => sub_lt_sub_right (mul_lt_mul_of_pos_left
        (anti (add_nonneg hx h0) (add_nonneg hy h0) (by linarith)) (sub_pos.2 hq1)) _) hf
    have hr : HasDerivAt R ((1-q)*deriv (deriv p) (e abar+v)) (e abar) := by
      simpa [R,Function.comp_def] using! ((((hp.diff2 (e abar+v)).hasDerivAt.comp (e abar)
        ((hasDerivAt_id' (e abar)).add_const v)).const_mul (1-q)).sub_const γ)
    have he := implicitSlope hd hc ((hp.diff2 (e abar+u)).hasDerivAt.const_mul q) hr
      (hf.mono fun t ht => ht.2.2) hn
    have hd' := (((hp.diff (e abar+u)).hasDerivAt.comp abar (he.add hd)).const_mul q).add
      (((hp.diff (e abar+v)).hasDerivAt.comp abar (he.add_const v)).const_mul (1-q))
    have he0 : 0 < e abar := ((spec abar ha.le).2.1 hm).1
    have hx := add_pos_of_pos_of_nonneg he0 hu
    have hy := add_pos_of_pos_of_nonneg he0 h0
    have hx' := pos _ hx.le
    have hy' := pos _ hy.le
    have hneg (x : ℝ) (hx : 0 < x) : deriv (deriv p) x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact anti.antitoneOn.derivWithin_nonpos
    have dn : Dsec p h γ s abar q < 0 := lt_of_le_of_ne (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hq0.le (hneg _ hx))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq1.le) (hneg _ hy))) hn
    let K := q*(1-q)*deriv p (e abar+v)*deriv p (e abar+u)*deriv (h s) abar / (-Dsec p h γ s abar q)
    have hk : 0 < K := div_pos (mul_pos (mul_pos (mul_pos (mul_pos hq0 (sub_pos.2 hq1)) hy') hx') hha)
      (neg_pos.2 dn)
    let A := -(arrowPrattCoefficient p (e abar+u)-arrowPrattCoefficient p (e abar+v))
    refine ⟨K*A,?_,?_⟩
    · convert! hd' using 1
      have hn' : q * deriv (deriv p) (e abar+u) + (1-q)*deriv (deriv p) (e abar+v) ≠ 0 := hn
      dsimp [K,A,arrowPrattCoefficient,Dsec,e,u,v] at hn' hx' hy' ⊢
      field_simp
      ring
    · rw [sign_mul, sign_pos hk, one_mul]
  · intro hm
    have hder : HasDerivAt (fun b => q*p (h s b)+(1-q)*p v) (q*(deriv p u*deriv (h s) abar)) abar :=
      (((hp.diff u).hasDerivAt.comp abar hd).const_mul q).add_const _
    refine ⟨_,hder.congr_of_eventuallyEq ?_,sign_pos (mul_pos hq0 (mul_pos (pos _ hu) hha))⟩
    filter_upwards [lt_mem_nhds ha,cont.continuousAt.eventually (gt_mem_nhds hm)] with t ht ht'
    unfold pstar
    rw [(spec t (show 0 < t from ht).le).2.2 ht',zero_add,zero_add]
