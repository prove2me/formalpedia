-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.stage_verification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:19:45.544346+00:00
-- url     : https://prove2.me/submissions/533f18be-7ec1-4781-9e3c-6e541671e0e0

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB
import Definitions.hex_ad.hex_bf.Def_DoubleMoralHazard_Baseline_StageDefs

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

lemma ac_comp_lip {f g : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfs : ∀ x ∈ uIcc a b, f x ∈ s)
    (hg : LipschitzOnWith K g s) : AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hEs => ?_⟩
  have hsum := hδf E hE hEs
  calc ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (f (E.2 i).1) (f (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (lipschitzOnWith_iff_dist_le_mul.mp hg) _ (hfs _ (hE.1 i hi).1) _
          (hfs _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Properties of `H = F + id` for a concave `F` with `F' ≥ -1`. -/
lemma H_slope (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    0 ≤ (F y + y) - (F x + x) ∧
      (F y + y) - (F x + x) ≤ (derivWithin F (Ici 0) 0 + 1) * (y - x) := by
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp
  have hxm : x ∈ Ici (0:ℝ) := hx
  have hym : y ∈ Ici (0:ℝ) := hx.trans hxy
  have h1 := hconc.slope_le_derivWithin hxm hym h (hdiff x hxm)
  have h2 := hconc.derivWithin_le_slope hxm hym h (hdiff y hym)
  have h3 := hconc.antitoneOn_derivWithin hdiff (Set.self_mem_Ici) hxm hx
  have h4 := hder y (hx.trans hxy)
  rw [slope_def_field] at h1 h2
  have hpos : 0 < y - x := by linarith
  rw [div_le_iff₀ hpos] at h1
  rw [le_div_iff₀ hpos] at h2
  constructor
  · nlinarith
  · nlinarith

lemma measurableSet_stageSet (θ : ℝ≥0∞) : MeasurableSet (stageSet θ) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- The density `k(v) = 1_S(v) e^{-a v} µ J̄(v)`. -/
noncomputable def kfun (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (v : ℝ) : ℝ :=
  (stageSet θ).indicator
    (fun v => Real.exp (-((P.r + P.mu) * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v))) v

lemma kfun_nonneg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu0 : ∀ t, 0 ≤ Ju t)
    (hJo0 : ∀ t, 0 ≤ Jo t) (v : ℝ) : 0 ≤ kfun P θ Ju Jo v := by
  unfold kfun
  apply Set.indicator_nonneg
  intro x _
  have := P.p_lt_one
  have := P.p_pos
  have := P.mu_pos
  have h1 := hJu0 x
  have h2 := hJo0 x
  have : 0 ≤ 1 - P.p := by linarith
  positivity

lemma kfun_integrable (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ)) :
    Integrable (kfun P θ Ju Jo) := by
  unfold kfun
  rw [integrable_indicator_iff (measurableSet_stageSet θ)]
  have := hint.const_mul P.mu
  refine this.congr ?_
  filter_upwards with v
  ring

lemma kfun_eq_zero_of_neg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (v : ℝ) (hv : v < 0) :
    kfun P θ Ju Jo v = 0 := by
  unfold kfun
  apply Set.indicator_of_notMem
  intro h; exact absurd h.1 (not_le.mpr hv)

lemma Wnp_eq (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hk : Integrable (kfun P θ Ju Jo)) (t : ℝ) (ht : 0 ≤ t) :
    Wnp P θ Ju Jo t = Real.exp ((P.r + P.mu) * t) *
      ((∫ v, kfun P θ Ju Jo v) - ∫ v in (0:ℝ)..t, kfun P θ Ju Jo v) := by
  unfold Wnp
  set a := P.r + P.mu
  have h1 : ∀ v, Real.exp (-(a * (v - t))) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v)) =
      Real.exp (a * t) * (Real.exp (-(a * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v))) := by
    intro v
    rw [show Real.exp (-(a * (v - t))) = Real.exp (a * t) * Real.exp (-(a * v)) by
      rw [← Real.exp_add]; ring_nf]
    ring
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  have h2 : ∫ v in stageSet θ ∩ Ici t,
      Real.exp (-(a * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v)) =
      ∫ v in Ici t, kfun P θ Ju Jo v := by
    unfold kfun
    rw [setIntegral_indicator (measurableSet_stageSet θ), Set.inter_comm]
  rw [h2, integral_Ici_eq_integral_Ioi]
  have h3 := integral_add_compl (measurableSet_Ioi (a := t)) hk
  rw [compl_Ioi] at h3
  have h4 : ∫ v in Iic t, kfun P θ Ju Jo v = ∫ v in (0:ℝ)..t, kfun P θ Ju Jo v := by
    rw [intervalIntegral.integral_of_le ht, ← Iic_union_Ioc_eq_Iic ht,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hk.integrableOn
        hk.integrableOn]
    have h5 : ∫ v in Iic (0:ℝ), kfun P θ Ju Jo v = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      exact kfun_eq_zero_of_neg P θ Ju Jo v hv
    rw [h5, zero_add]
  rw [← h4]
  linarith

lemma Wnp_nonneg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu0 : ∀ t, 0 ≤ Ju t)
    (hJo0 : ∀ t, 0 ≤ Jo t) (t : ℝ) : 0 ≤ Wnp P θ Ju Jo t := by
  unfold Wnp
  apply setIntegral_nonneg_of_ae
  filter_upwards with v
  have := P.p_lt_one
  have := P.p_pos
  have := P.mu_pos
  have h1 := hJu0 v
  have h2 := hJo0 v
  have : 0 ≤ 1 - P.p := by linarith
  positivity

lemma H_lip (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) :
    LipschitzOnWith (derivWithin F (Ici 0) 0 + 1).toNNReal (fun z => F z + z) (Ici 0) := by
  have hK : 0 ≤ derivWithin F (Ici 0) 0 + 1 := by linarith [hder 0 le_rfl]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := H_slope F hconc hdiff hder x y hx h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := H_slope F hconc hdiff hder y x hy h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2

lemma key_alg (P : Params) (F : ℝ → ℝ) (w ju jo : ℝ)
    (hPhi : Phi P F w (ju - w) (jo - w) ≤ 0) :
    P.mu * (P.p * (P.Ru + (F ju + ju)) + (1 - P.p) * (P.Ro + (F jo + jo))) - P.c ≤
      (P.r + P.mu) * (F w + w) - (derivWithin F (Ici 0) w + 1) *
        ((P.r + P.mu) * w - P.mu * (P.p * ju + (1 - P.p) * jo)) := by
  unfold Phi at hPhi
  rw [show w + (ju - w) = ju by ring, show w + (jo - w) = jo by ring] at hPhi
  linarith

noncomputable def Wf (a C : ℝ) (K : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (a * t) * (C - K t)

lemma hasDerivAt_G (F : ℝ → ℝ) (hdiff : DifferentiableOn ℝ F (Ici 0)) (a C : ℝ) (K : ℝ → ℝ)
    (hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf a C K y) (x κ : ℝ) (hx : 0 < x) (hK : HasDerivAt K κ x) :
    HasDerivAt (fun y => Real.exp (-(a * y)) * (F (Wf a C K y) + Wf a C K y))
      (Real.exp (-(a * x)) * (-a * (F (Wf a C K x) + Wf a C K x) +
        (derivWithin F (Ici 0) (Wf a C K x) + 1) * (a * Wf a C K x - Real.exp (a * x) * κ))) x := by
  have he : HasDerivAt (fun y => Real.exp (a * y)) (Real.exp (a * x) * (a * 1)) x :=
    ((hasDerivAt_id x).const_mul a).exp
  have hCK : HasDerivAt (fun y => C - K y) (0 - κ) x := (hasDerivAt_const x C).sub hK
  have hW : HasDerivAt (Wf a C K) (Real.exp (a * x) * (a * 1) * (C - K x) +
      Real.exp (a * x) * (0 - κ)) x := he.mul hCK
  have hF : HasDerivWithinAt F (derivWithin F (Ici 0) (Wf a C K x)) (Ici 0) (Wf a C K x) :=
    (hdiff _ (hWnn x hx.le)).hasDerivWithinAt
  have hev : ∀ᶠ y in 𝓝 x, Wf a C K y ∈ Ici (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hWnn y (le_of_lt hy)
  have hFW := hF.comp_hasDerivAt x hW hev
  have hH := hFW.add hW
  have hen : HasDerivAt (fun y => Real.exp (-(a * y))) (Real.exp (-(a * x)) * (-(a * 1))) x :=
    ((hasDerivAt_id x).const_mul a).neg.exp
  have hG := hen.mul hH
  refine HasDerivAt.congr_deriv hG ?_
  simp only [Pi.add_apply, Function.comp_apply]
  unfold Wf
  ring

lemma G_ac (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (a C : ℝ) (k : ℝ → ℝ)
    (hk : Integrable k) (b : ℝ) (hb : 0 ≤ b)
    (hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y) :
    AbsolutelyContinuousOnInterval (fun y => Real.exp (-(a * y)) *
      (F (Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y) +
        Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y)) 0 b := by
  have hKac : AbsolutelyContinuousOnInterval (fun y => ∫ v in (0:ℝ)..y, k v) 0 b :=
    (hk.intervalIntegrable).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 b :=
    (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
  have hCK := hconst.fun_sub hKac
  have hexp : AbsolutelyContinuousOnInterval (fun y => Real.exp (a * y)) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hexpn : AbsolutelyContinuousOnInterval (fun y => Real.exp (-(a * y))) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hWac : AbsolutelyContinuousOnInterval (Wf a C (fun y => ∫ v in (0:ℝ)..y, k v)) 0 b :=
    hexp.fun_mul hCK
  have hHW := ac_comp_lip hWac (s := Ici 0) (fun y hy => by
      rw [uIcc_of_le hb] at hy
      exact hWnn y hy.1) (H_lip F hconc hdiff hder)
  exact hexpn.fun_mul hHW

lemma Wnp_eq_Wf (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hk : Integrable (kfun P θ Ju Jo)) (t : ℝ) (ht : 0 ≤ t) :
    Wnp P θ Ju Jo t = Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) t := by
  rw [Wnp_eq P θ Ju Jo hk t ht]; rfl

/-- Stage verification inequality: if the post-event values satisfy the local incentive
constraints relative to `W'`, then the principal's stage surplus, valued with `H = F + id`
at the post-event values, is at most `H(W'(0))`. -/
theorem stage_verif (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M)
    (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ))
    (hIC : ∀ᵐ t ∂volume, t ∈ stageSet θ →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t) :
    ∫ t in stageSet θ, Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hR := P.Ru_pos
  have hRo := P.Ro_nonneg
  have hc := P.c_pos
  have ha0 : 0 < P.r + P.mu := by linarith
  have hk : Integrable (kfun P θ Ju Jo) := kfun_integrable P θ Ju Jo hint
  have hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y := by
    intro y hy
    rw [← Wnp_eq_Wf P θ Ju Jo hk y hy]
    exact Wnp_nonneg P θ Ju Jo hJu0 hJo0 y
  have hH0 : ∀ x, 0 ≤ x → 0 ≤ F x + x := by
    intro x hx
    have := (H_slope F hconc hdiff hder 0 x le_rfl hx).1
    rw [hF0] at this; linarith
  have hM0 : 0 ≤ M := by have := hM 0 le_rfl; rw [hF0] at this; linarith
  -- measurability of the integrand
  have hFc : Continuous (fun y => F (max y 0)) :=
    hdiff.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun y => le_max_right y 0)
  have hFJu : Measurable (fun t => F (Ju t)) := by
    have : (fun t => F (Ju t)) = fun t => F (max (Ju t) 0) := by
      funext t; rw [max_eq_left (hJu0 t)]
    rw [this]; exact hFc.measurable.comp hJu
  have hFJo : Measurable (fun t => F (Jo t)) := by
    have : (fun t => F (Jo t)) = fun t => F (max (Jo t) 0) := by
      funext t; rw [max_eq_left (hJo0 t)]
    rw [this]; exact hFc.measurable.comp hJo
  set f : ℝ → ℝ := fun t => Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) with hfdef
  have hfm : Measurable f := by
    simp only [hfdef]
    refine (Real.continuous_exp.measurable.comp ((measurable_id.const_mul _).neg)).mul ?_
    exact (((((hFJu.add hJu).const_add _).const_mul _).add
      (((hFJo.add hJo).const_add _).const_mul _)).const_mul _).sub_const _
  set B := P.mu * (P.Ru + P.Ro + 2 * M) + P.c with hB
  have hbound : ∀ t, ‖f t‖ ≤ Real.exp (-((P.r + P.mu) * t)) * B := by
    intro t
    have h1 := hH0 (Ju t) (hJu0 t)
    have h2 := hH0 (Jo t) (hJo0 t)
    have h1' := hM (Ju t) (hJu0 t)
    have h2' := hM (Jo t) (hJo0 t)
    have q1 : 0 ≤ P.p * (P.Ru + (F (Ju t) + Ju t)) := by positivity
    have q2 : 0 ≤ (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)) :=
      mul_nonneg (by linarith) (by linarith)
    have q3 : P.p * (P.Ru + (F (Ju t) + Ju t)) ≤ P.Ru + M := by
      have := mul_le_of_le_one_left (by linarith : (0:ℝ) ≤ P.Ru + (F (Ju t) + Ju t)) hp1.le
      linarith
    have q4 : (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)) ≤ P.Ro + M := by
      have := mul_le_of_le_one_left (by linarith : (0:ℝ) ≤ P.Ro + (F (Jo t) + Jo t))
        (by linarith : 1 - P.p ≤ 1)
      linarith
    have hin : |P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c| ≤ B := by
      rw [abs_le]
      constructor
      · have : 0 ≤ P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) +
            (1 - P.p) * (P.Ro + (F (Jo t) + Jo t))) := by positivity
        nlinarith
      · have : P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) +
            (1 - P.p) * (P.Ro + (F (Jo t) + Jo t))) ≤ P.mu * (P.Ru + P.Ro + 2 * M) := by
          apply mul_le_mul_of_nonneg_left _ hmu.le; linarith
        linarith
    simp only [hfdef]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
  have hdom : IntegrableOn (fun x => Real.exp (-((P.r + P.mu) * x)) * B) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 ha0).mul_const B
    exact IntegrableOn.congr_fun this (fun x _ => by simp only [neg_mul]) measurableSet_Ioi
  have hfint : IntegrableOn f (Ioi 0) :=
    Integrable.mono' hdom hfm.aestronglyMeasurable (ae_of_all _ hbound)
  -- the main bound on bounded windows
  have hmain : ∀ b, 0 ≤ b → Ioo 0 b ⊆ stageSet θ →
      ∫ x in (0:ℝ)..b, f x ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by
    intro b hb hbS
    have hGac := G_ac F hconc hdiff hder (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (kfun P θ Ju Jo) hk b hb hWnn
    have hFTC := hGac.integral_deriv_eq_sub
    have hderiv_ae := LocallyIntegrable.ae_hasDerivAt_integral hk.locallyIntegrable
    have hfii : IntervalIntegrable f volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (hfint.mono_set Ioc_subset_Ioi_self)
    have hle : ∫ x in (0:ℝ)..b, f x ≤ ∫ x in (0:ℝ)..b, -(deriv (fun y => Real.exp (-((P.r + P.mu) * y)) *
        (F (Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v) (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y) +
          Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
            (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y)) x) := by
      apply intervalIntegral.integral_mono_ae_restrict hb hfii hGac.intervalIntegrable_deriv.neg
      rw [EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hderiv_ae, hIC] with x hx1 hx2 hx3
      have hxS : x ∈ stageSet θ := hbS hx3
      obtain ⟨hic1, hic2⟩ := hx2 hxS
      have hd := hasDerivAt_G F hdiff (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
        (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) hWnn x (kfun P θ Ju Jo x) hx3.1 (hx1 0)
      rw [Pi.neg_apply, hd.deriv]
      have hkx : kfun P θ Ju Jo x = Real.exp (-((P.r + P.mu) * x)) *
          (P.mu * (P.p * Ju x + (1 - P.p) * Jo x)) := Set.indicator_of_mem hxS _
      rw [← Wnp_eq_Wf P θ Ju Jo hk x hx3.1.le, hkx]
      set W := Wnp P θ Ju Jo x
      have hW0 : 0 ≤ W := Wnp_nonneg P θ Ju Jo hJu0 hJo0 x
      have hPh := hPhi W (Ju x - W) (Jo x - W) hW0 (by linarith) (by linarith)
        (by linarith [hJo0 x])
      have halg := key_alg P F W (Ju x) (Jo x) hPh
      have hee : Real.exp ((P.r + P.mu) * x) * (Real.exp (-((P.r + P.mu) * x)) *
          (P.mu * (P.p * Ju x + (1 - P.p) * Jo x))) = P.mu * (P.p * Ju x + (1 - P.p) * Jo x) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [hee]
      simp only [hfdef]
      have hpos := (Real.exp_pos (-((P.r + P.mu) * x))).le
      have := mul_le_mul_of_nonneg_left halg hpos
      linarith
    rw [intervalIntegral.integral_neg, hFTC] at hle
    have hGb : 0 ≤ Real.exp (-((P.r + P.mu) * b)) *
        (F (Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v) (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) b) +
          Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
            (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) b) :=
      mul_nonneg (Real.exp_pos _).le (hH0 _ (hWnn b hb))
    have hG0 := Wnp_eq_Wf P θ Ju Jo hk 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hle ⊢
    rw [hG0]
    linarith
  by_cases hθ : θ = ⊤
  · have hS : stageSet θ = Ici 0 := by
      ext t; simp [stageSet, hθ]
    rw [hS, integral_Ici_eq_integral_Ioi]
    have hT := intervalIntegral_tendsto_integral_Ioi 0 hfint tendsto_id
    refine le_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop 0] with b hb
    exact hmain b hb (by rw [hS]; exact fun t ht => le_of_lt ht.1)
  · have hS : stageSet θ = Ico 0 θ.toReal := by
      ext t
      simp only [stageSet, mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1 hθ).mp h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1 hθ).mpr h2⟩
    rw [hS, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    exact hmain _ ENNReal.toReal_nonneg (by rw [hS]; exact Ioo_subset_Ico_self)

end DoubleMoralHazard.Baseline

open DoubleMoralHazard.Baseline MeasureTheory Set in
theorem solution (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M)
    (θ : ENNReal) (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ))
    (hIC : ∀ᵐ t ∂volume, t ∈ stageSet θ →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t) :
    ∫ t in stageSet θ, Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 :=
  stage_verif P F hPhi hconc hdiff hder hF0 M hM θ Ju Jo hJu hJo hJu0 hJo0 hint hIC
