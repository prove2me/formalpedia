-- Prove2me | solution 1 for HumanAIProd.proposition_E_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:45.784367+00:00
-- url     : https://prove2.me/submissions/54a3bf63-39be-4fde-9f89-7ea299eee6c3

import Mathlib
import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex
import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

open HumanAIProd Set Filter

open MDPFinance.FinancialMarkets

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

private lemma posSlope {p c : ℝ → ℝ} (h : IsConvexModel p c) (x : ℝ) (hx : 0 ≤ x) :
    0 < deriv p x := by
  have hy : x < x+1 := by linarith
  have hl := h.p_mono hx (hx.trans hy.le) hy
  apply lt_trans _ (h.p_concave.slope_lt_of_hasDerivAt hx (hx.trans hy.le) hy (h.p_diff x).hasDerivAt)
  rw [slope_def_field]
  exact div_pos (sub_pos.2 hl) (sub_pos.2 hy)

private lemma optimalQ {p c : ℝ → ℝ} {s q a x R : ℝ} (h : IsConvexModel p c)
    (hs : 0 ≤ s) (hq : 0 < q) (hq' : q < 1) (ha : 0 ≤ a) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hlt : deriv p x < deriv c R) :
    let e := effortCq p c s a q
    let d := q * deriv p (s+e+a) + (1-q) * deriv p (s+e) - deriv c e
    0 ≤ e ∧ e ≤ x+R ∧ d ≤ 0 ∧ (0 < e → d = 0) := by
  have P := h.p_concave.strictAntiOn_deriv (fun t _ => h.p_diff t)
  have C := h.c_convex.strictMonoOn_deriv (fun t _ => h.c_diff t)
  apply firstOrder (fun e => q*p (s+e+a) + (1-q)*p (s+e) - c e)
    (fun e => q * deriv p (s+e+a) + (1-q) * deriv p (s+e) - deriv c e) _ _ _ (add_nonneg hx hR)
  · have h1 := P.antitoneOn hx (show 0 ≤ s+(x+R)+a by linarith) (by linarith)
    have h2 := P.antitoneOn hx (show 0 ≤ s+(x+R) by linarith) (by linarith)
    have h3 := C.monotoneOn hR (add_nonneg hx hR) (by linarith)
    linarith only [hlt,h3,mul_le_mul_of_nonneg_left h1 hq.le,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq'.le)]
  · intro e
    have he := (hasDerivAt_id' e).const_add s
    simpa [Function.comp_def] using! ((((h.p_diff (s+e+a)).hasDerivAt.comp e
      (he.add_const a)).const_mul q).add (((h.p_diff (s+e)).hasDerivAt.comp e he).const_mul (1-q))).sub
      (h.c_diff e).hasDerivAt
  · have hp := h.p_diff2.continuous
    have hc := h.c_diff2.continuous
    fun_prop
  · intro i hi j hj hij
    have hi' := add_nonneg hs hi
    have hj' := add_nonneg hs hj
    exact sub_lt_sub (add_lt_add (mul_lt_mul_of_pos_left
      (P (add_nonneg hi' ha) (add_nonneg hj' ha) (by linarith)) hq)
      (mul_lt_mul_of_pos_left (P hi' hj' (by linarith)) (sub_pos.2 hq'))) (C hi hj hij)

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
  have h1 : ((e y+u y)-(e a+u a))*b y = P (e y+u y)-P (e a+u a) := sub_smul_dslope P (e a+u a) (e y+u y)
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

theorem solution (p c : ℝ → ℝ) (s q : ℝ) (hpc : IsConvexModel p c) (hs : 0 ≤ s)
    (hq0 : 0 < q) (hq1 : q < 1) (hslope : deriv c 0 ≤ (1 - q) * deriv p s) :
    (ConditionE4 p c →
        ∃ A0 : ℝ, 0 ≤ A0 ∧ StrictAntiOn (fun abar => pstarCq p c s abar q) (Ici A0)) ∧
      (IsDARA p → StrictMonoOn (fun abar => pstarCq p c s abar q) (Ici 0)) := by
  obtain ⟨z,R,hz,hR,hlt⟩ := hpc.limits
  have P := hpc.p_concave.strictAntiOn_deriv (fun t _ => hpc.p_diff t)
  have C := hpc.c_convex.strictMonoOn_deriv (fun t _ => hpc.c_diff t)
  let u := fun t : ℝ => s+max t 0
  let e := fun t : ℝ => effortCq p c s (max t 0) q
  let x := fun t => s+e t
  let y := fun t => e t+u t
  let F := fun t => q*deriv p t
  let G := fun t => (1-q)*deriv p (s+t)-deriv c t
  let S := fun t => q*p (y t)+(1-q)*p (x t)
  have info (t : ℝ) : 0 < e t ∧ 0 < x t ∧ 0 < y t ∧ F (y t)+G (e t) = 0 := by
    obtain ⟨he,_,hn,he'⟩ := optimalQ hpc hs hq0 hq1 (le_max_right t 0) hz hR hlt
    have hpos : 0 < e t := by
      change 0 ≤ e t at he
      rcases he.eq_or_lt with h|h
      · change q*deriv p (s+e t+max t 0)+(1-q)*deriv p (s+e t)-deriv c (e t) ≤ 0 at hn
        rw [← h,add_zero] at hn
        linarith only [hn,hslope,mul_pos hq0 (posSlope hpc _ (add_nonneg hs (le_max_right t 0)))]
      exact h
    refine ⟨hpos,add_pos_of_nonneg_of_pos hs hpos,add_pos_of_pos_of_nonneg hpos
      (add_nonneg hs (le_max_right t 0)),?_⟩
    unfold F G y u
    rw [show e t + (s+max t 0) = s+e t+max t 0 by ring,← add_sub_assoc]
    exact he' hpos
  have antiF : StrictAntiOn F (Ici 0) := fun i hi j hj hij => mul_lt_mul_of_pos_left (P hi hj hij) hq0
  have antiG : StrictAntiOn G (Ici 0) := by
    intro i hi j hj hij
    exact sub_lt_sub (mul_lt_mul_of_pos_left (P (add_nonneg hs hi) (add_nonneg hs hj)
      (by linarith)) (sub_pos.2 hq1)) (C hi hj hij)
  have hu : Continuous u := by unfold u; fun_prop
  have he : Continuous e := continuous_iff_continuousAt.2 fun a => responseContinuity hu.continuousAt
    antiF antiG (Eventually.of_forall fun t => ⟨(info t).1.le,(info t).2.2.1.le,(info t).2.2.2⟩)
  have hc : Continuous S := by
    have hp := hpc.p_diff.continuous
    unfold S x y
    fun_prop
  have eq (t : ℝ) (ht : 0 ≤ t) : pstarCq p c s t q = S t := by
    unfold S x y u e pstarCq
    rw [max_eq_left ht,show effortCq p c s t q+(s+t) = s+effortCq p c s t q+t by ring]
  let A := arrowPrattCoefficient p
  let L := fun t => (1-q)*deriv p (x t)
  let J := fun t => L t * (A (y t)-A (x t))-deriv (deriv c) (e t)
  let B := fun t => q*deriv (deriv p) (y t)
  let D := fun t => (1-q)*deriv (deriv p) (x t)-deriv (deriv c) (e t)
  have hL (t : ℝ) : 0 < L t := mul_pos (sub_pos.2 hq1) (posSlope hpc _ (info t).2.1.le)
  have hJ (t : ℝ) : F (y t)*J t = F (y t)*D t - L t*B t := by
    have h1 := posSlope hpc _ (info t).2.1.le
    have h2 := posSlope hpc _ (info t).2.2.1.le
    unfold J L A arrowPrattCoefficient F D B
    field_simp
    ring
  have hd (t : ℝ) (ht : 0 < t) (hj : J t ≠ 0) : B t + D t < 0 ∧
      deriv S t = F (y t)*J t/(B t+D t) := by
    have h1 : B t ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hq0.le
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (info t).2.2.1)]
      exact P.antitoneOn.derivWithin_nonpos
    have h2 : D t ≤ 0 := by
      have hG : HasDerivAt G (D t) (e t) := by
        simpa [Function.comp_def,G,D,x] using!
          ((((hpc.p_diff2 (s+e t)).hasDerivAt.comp (e t) ((hasDerivAt_id' (e t)).const_add s)).const_mul
            (1-q)).sub (hpc.c_diff2 (e t)).hasDerivAt)
      rw [← hG.deriv,← derivWithin_of_mem_nhds (Ici_mem_nhds (info t).1)]
      exact antiG.antitoneOn.derivWithin_nonpos
    have hn : B t + D t < 0 := by
      by_contra! h
      have hz : F (y t)*J t ≠ 0 := mul_ne_zero (mul_pos hq0 (posSlope hpc _ (info t).2.2.1.le)).ne' hj
      apply hz
      rw [hJ,show B t = 0 by linarith,show D t = 0 by linarith]
      ring
    refine ⟨hn,?_⟩
    have du : HasDerivAt u 1 t := by
      apply ((hasDerivAt_id' t).const_add s).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with z hz using congrArg (s+·) (max_eq_left (show 0 < z from hz).le)
    have dG : HasDerivAt G (D t) (e t) := by
      simpa [Function.comp_def,G,D,x] using!
        ((((hpc.p_diff2 (s+e t)).hasDerivAt.comp (e t) ((hasDerivAt_id' (e t)).const_add s)).const_mul
          (1-q)).sub (hpc.c_diff2 (e t)).hasDerivAt)
    have dF : HasDerivAt F (B t) (e t+u t) := (hpc.p_diff2 _).hasDerivAt.const_mul q
    have de := implicitSlope du he.continuousAt dF dG (Eventually.of_forall fun z => (info z).2.2.2) hn.ne
    have dp := (((hpc.p_diff (y t)).hasDerivAt.comp t (de.add du)).const_mul q).add
      (((hpc.p_diff (x t)).hasDerivAt.comp t (de.const_add s)).const_mul (1-q))
    rw [hJ]
    convert! dp.deriv using 1
    unfold F L
    field_simp [hn.ne]
    ring
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h s hs q hq0 hq1
    refine ⟨max a 0,le_max_right _ _,?_⟩
    have dec : StrictAntiOn S (Ici (max a 0)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      intro t ht
      rw [interior_Ici,mem_Ioi,max_lt_iff] at ht
      have hpos : 0 < J t := by
        apply sub_pos.2
        apply (div_lt_iff₀' (hL t)).1
        unfold L A x y u e
        rw [max_eq_left ht.2.le,show effortCq p c s t q+(s+t) = s+effortCq p c s t q+t by ring]
        exact ha t ht.1.le
      obtain ⟨hn,hder⟩ := hd t ht.2 hpos.ne'
      rw [hder]
      exact div_neg_of_pos_of_neg (mul_pos (mul_pos hq0 (posSlope hpc _ (info t).2.2.1.le)) hpos) hn
    intro i hi j hj hij
    change pstarCq p c s j q < pstarCq p c s i q
    rw [eq i ((le_max_right _ _).trans hi),eq j ((le_max_right _ _).trans hj)]
    exact dec hi hj hij
  · intro h
    have inc : StrictMonoOn S (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      have hxy : x t < y t := by unfold x y u; rw [max_eq_left ht.le]; linarith
      have hA := h (info t).2.1.le (info t).2.2.1.le hxy
      have hcc : 0 ≤ deriv (deriv c) (e t) := by
        rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (info t).1)]
        exact C.monotoneOn.derivWithin_nonneg
      have hneg : J t < 0 := sub_neg.2 ((mul_neg_of_pos_of_neg (hL t) (sub_neg.2 hA)).trans_le hcc)
      obtain ⟨hn,hder⟩ := hd t ht hneg.ne
      rw [hder]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
        (mul_pos hq0 (posSlope hpc _ (info t).2.2.1.le)) hneg) hn
    intro i hi j hj hij
    change pstarCq p c s i q < pstarCq p c s j q
    rw [eq i hi,eq j hj]
    exact inc hi hj hij
