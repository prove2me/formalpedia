-- Prove2me | solution 1 for ExPostPrivacy.gaussian_test_version
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:35:19.105363+00:00
-- url     : https://prove2.me/submissions/6ffb9695-4b14-427e-9f9b-8405df0dd1b7

import Theorems.hex_24.hex_b1.Thm_ExPostPrivacy_whitehouse_lemma_A_1

open MeasureTheory ProbabilityTheory ExPostPrivacy Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private theorem brownian_version {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ᵐ w ∂μ, ∀ t, Y t w = B t w) ∧
      (∀ t, Measurable (Y t)) ∧ IsBrownianReal Y μ := by
  let u := denseSeq ℝ≥0
  let D := fun i => (hB.aemeasurable (u i)).mk (B (u i))
  have hm (i : ℕ) : Measurable (D i) := (hB.aemeasurable _).measurable_mk
  have he : ∀ᵐ w ∂μ, ∀ i, B (u i) w = D i w :=
    ae_all_iff.mpr fun i => (hB.aemeasurable _).ae_eq_mk
  have hh := hB.cont.and he
  obtain ⟨N,hs,hn,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let Y := fun t => Nᶜ.indicator (B t)
  have hgood (w : Ω) (hw : w ∈ Nᶜ) : Continuous (fun t => B t w) ∧ ∀ i, B (u i) w = D i w :=
    by_contra fun hn => hw (hs hn)
  have hy : ∀ᵐ w ∂μ, ∀ t, Y t w = B t w := by
    have hc : ∀ᵐ w ∂μ, w ∈ Nᶜ := by simpa [ae_iff] using hz
    exact hc.mono (fun w hw t => Set.indicator_of_mem hw _)
  refine ⟨Y,hy,?_,hB.toIsPreBrownianReal.congr (fun t => hy.mono (fun _ hw => (hw t).symm)),?_⟩
  · intro t
    obtain ⟨v,hv,hvt⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℝ≥0 t)
    choose i hi using hv
    refine measurable_of_tendsto_metrizable (fun k => (hm (i k)).indicator hn.compl) ?_
    rw [tendsto_pi_nhds]
    intro w
    by_cases hw : w ∈ Nᶜ
    · obtain ⟨hcont,hd⟩ := hgood w hw
      simp only [Set.indicator_of_mem hw,Y,← hd]
      have hu : u ∘ i = v := funext hi
      exact (hcont.tendsto t).comp (show Tendsto (u ∘ i) atTop (𝓝 t) by rwa [hu])
    · simp only [Y,Set.indicator_of_notMem hw]
      exact tendsto_const_nhds
  · filter_upwards [hy,hB.cont] with w hw hc
    simpa only [hw] using hc

private noncomputable def E (θ : ℝ) (t : ℝ≥0) (x : ℝ) :=
  Real.exp (θ*x - t*θ^2/2)

private noncomputable def logMix (a v : ℝ) (t : ℝ≥0) (x : ℝ) :=
  (2*a*x + v*x^2 - a^2*(t:ℝ))/(2*(1+v*(t:ℝ))) - Real.log (1+v*(t:ℝ))/2

private theorem gaussian_mix (a v : ℝ) (hv : 0 ≤ v) (t : ℝ≥0) (x : ℝ) :
    (∫ θ, E θ t x ∂gaussianReal a v.toNNReal) = Real.exp (logMix a v t x) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    simp only [Real.toNNReal_zero,gaussianReal_zero_var,integral_dirac,E,logMix]
    congr 1
    simp only [zero_mul,add_zero,mul_one,Real.log_one,zero_div,sub_zero]
    ring
  have hp : 0 < 1+v*(t:ℝ) := by positivity
  let m := (a+v*x)/(1+v*t)
  let s := (v/(1+v*t)).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have he (θ : ℝ) :
      gaussianPDFReal a v.toNNReal θ • E θ t x =
        Real.exp (logMix a v t x) * gaussianPDFReal m s θ := by
    have h₁ : -(θ-a)^2/(2*v) + (θ*x - t*θ^2/2) =
        (2*a*x + v*x^2 - a^2*(t:ℝ))/(2*(1+v*(t:ℝ))) +
        (-(θ-m)^2 / (2*(v/(1+v*t)))) := by
      unfold m
      field_simp
      ring
    have h₂ : Real.sqrt (2*Real.pi*(v/(1+v*t))) =
        Real.sqrt (2*Real.pi*v) / Real.sqrt (1+v*t) := by
      rw [← mul_div_assoc,Real.sqrt_div (by positivity)]
    have h₃ : Real.exp (Real.log (1+v*t)/2) = Real.sqrt (1+v*t) :=
      by rw [Real.exp_half,Real.exp_log hp]
    unfold gaussianPDFReal E logMix s
    rw [smul_eq_mul,Real.coe_toNNReal _ h.le, Real.coe_toNNReal _ (by positivity),
      h₂,mul_assoc,← Real.exp_add,h₁,Real.exp_add,Real.exp_sub,h₃]
    have hq := Real.sqrt_pos.mpr hp
    field_simp
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr h).ne']
  simp_rw [he]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ hs.ne',mul_one]

private theorem E_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {t : ℝ≥0} (hx : μ.map X = gaussianReal 0 t) (θ : ℝ) :
    (∫ w, E θ t (X w) ∂μ) = 1 := by
  simp only [E,Real.exp_sub]
  rw [integral_div,← mgf,mgf_gaussianReal hx]
  simp

private theorem E_set {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ℝ) (S : Set Ω)
    (hS : MeasurableSet[Filtration.natural B (fun i => (hm i).stronglyMeasurable) s] S) :
    (∫ w in S, E θ s (B s w) ∂μ) = ∫ w in S, E θ t (B t w) ∂μ := by
  have mh := (Filtration.natural B (fun i => (hm i).stronglyMeasurable)).le s S hS
  rw [Filtration.natural_eq_comap] at hS
  obtain ⟨R,hR,rfl⟩ := hS
  let H := fun (w : Ω) (i : Set.Iic s) => B i.val w
  let D := fun w => B (s+(t-s)) w - B s w
  let g := R.indicator (fun y => E θ s (y ⟨s,Set.mem_Iic.mpr le_rfl⟩))
  have hg : Measurable g := Measurable.indicator (by unfold E;fun_prop) hR
  have hD : Measurable D := (hm _).sub (hm _)
  have hi : IndepFun D H μ := (hB.indepFun_shift s).comp (measurable_pi_apply (t-s)) measurable_id
  have h : IndepFun (fun w => E θ (t-s) (D w)) (fun w => g (H w)) μ :=
    hi.comp (show Measurable (E θ (t-s)) by unfold E;fun_prop) hg
  have hx := h.integral_fun_mul_eq_mul_integral
    (by apply Measurable.aestronglyMeasurable;unfold E;fun_prop)
    (hg.comp (measurable_pi_lambda _ fun _ => hm _)).aestronglyMeasurable
  have hd : μ.map D = gaussianReal 0 (t-s) := ((hB.shift s).hasLaw_eval _).map_eq
  rw [E_mean hd,one_mul] at hx
  have he (w : Ω) : E θ (t-s) (D w) * E θ s (B s w) = E θ t (B t w) := by
    unfold E D
    rw [← Real.exp_add,add_tsub_cancel_of_le hst,NNReal.coe_sub hst]
    congr 1
    ring
  rw [← integral_indicator mh,← integral_indicator mh]
  change (∫ w, g (H w) ∂μ) = _
  rw [← hx]
  refine integral_congr_ae (ae_of_all _ (fun w => ?_))
  by_cases hw : H w ∈ R
  · simp [g,hw,show (fun w (i : Set.Iic s) => B i.val w) w ∈ R from hw]
    exact he w
  · simp [g,hw,show (fun w (i : Set.Iic s) => B i.val w) w ∉ R from hw]

private theorem E_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    Integrable (fun p : ℝ × Ω => E p.1 t (B t p.2)) (ν.prod μ) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold E;fun_prop)).mpr
  have he := E_mean (hB.hasLaw_eval t).map_eq
  constructor
  · refine ae_of_all _ (fun θ => ?_)
    by_contra hi
    exact zero_ne_one ((integral_undef hi).symm.trans (he θ))
  · have h (θ : ℝ) : (∫ w, ‖E θ t (B t w)‖ ∂μ) = 1 := by
      simpa only [E,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using he θ
    simp_rw [h]
    exact integrable_const _

private theorem M_martingale {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (a v : ℝ) (hv : 0 ≤ v) :
    ∃ F : Filtration ℝ≥0 m,
      Martingale (fun t w => Real.exp (logMix a v t (B t w))) F μ := by
  let F := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
  let ν := gaussianReal a v.toNNReal
  let M := fun t w => Real.exp (logMix a v t (B t w))
  have hmix (t : ℝ≥0) : M t = fun w => ∫ θ, E θ t (B t w) ∂ν :=
    funext fun w => (gaussian_mix a v hv t _).symm
  have hint (t : ℝ≥0) : Integrable (M t) μ := by
    rw [hmix t]
    exact (E_int hB hm ν t).integral_prod_right
  have hset (t : ℝ≥0) (s : Set Ω) :
      (∫ w in s, M t w ∂μ) = ∫ θ, ∫ w in s, E θ t (B t w) ∂μ ∂ν := by
    rw [hmix]
    symm
    apply integral_integral_swap
    exact (E_int hB hm ν t).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have adapted : StronglyAdapted F M := by
    intro t
    have ht : StronglyMeasurable[F t] (B t) :=
      Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) t
    let f := fun x : ℝ => Real.exp (logMix a v t x)
    have hf : Continuous f := by
      have hp : 0 < 1+v*(t:ℝ) := by positivity
      unfold f logMix
      fun_prop (disch := positivity)
    exact hf.comp_stronglyMeasurable ht
  refine ⟨F,adapted,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) ?_ (adapted s).aestronglyMeasurable).symm
  intro S hS _
  rw [hset,hset]
  exact integral_congr_ae (ae_of_all _ (fun θ => E_set hB hm s t hst θ S hS))

private theorem logMix_limit (a v : ℝ) (hv : 0 ≤ v) (hne : a ≠ 0 ∨ 0 < v) (z : ℝ) :
    Tendsto (fun n : ℕ => logMix a v n (Real.sqrt (n : ℝ)*z)) atTop atBot := by
  refine tendsto_atBot.mpr ?_
  intro b
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases hv.eq_or_lt with h|h
  · subst v
    have ha : a ≠ 0 := hne.resolve_right (lt_irrefl _)
    have ha' := sq_pos_of_ne_zero ha
    filter_upwards [ht.eventually (eventually_ge_atTop (4*(z^2-b)/a^2))] with n hn
    change 4*(z^2-b)/a^2 ≤ (n:ℝ) at hn
    rw [div_le_iff₀ ha'] at hn
    simp only [logMix,NNReal.coe_natCast,zero_mul,add_zero,mul_one,Real.log_one,zero_div,sub_zero]
    have hk := sq_nonneg (a*Real.sqrt (n:ℝ) - 2*z)
    rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at hk
    nlinarith
  · filter_upwards [ht.eventually (eventually_ge_atTop (Real.exp (z^2-2*b)/v))] with n hn
    change Real.exp (z^2-2*b)/v ≤ (n:ℝ) at hn
    rw [div_le_iff₀ h] at hn
    have hp : 0 < 1 + v*(n:ℝ) := by positivity
    have hl : z^2 - 2*b ≤ Real.log (1 + v*(n:ℝ)) :=
      (Real.le_log_iff_exp_le hp).mpr (by linarith)
    have hu : (2*a*(Real.sqrt (n:ℝ)*z) + v*(Real.sqrt (n:ℝ)*z)^2 - a^2*(n:ℝ)) /
        (2*(1+v*(n:ℝ))) ≤ z^2/2 := by
      rw [div_le_iff₀ (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have hk := sq_nonneg (a*Real.sqrt (n:ℝ) - z)
      rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at hk
      linarith
    simp only [logMix,NNReal.coe_natCast]
    linarith

private theorem expectation_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (a v : ℝ) (hv : 0 ≤ v) (hne : a ≠ 0 ∨ 0 < v) :
    Tendsto (fun n : ℕ => ∫ w, min 1 (Real.exp (logMix a v n (B n w))) ∂μ) atTop (𝓝 0) := by
  let f := fun (n : ℕ) z => min 1 (Real.exp (logMix a v n (Real.sqrt (n:ℝ)*z)))
  have he (n : ℕ) : (∫ w, min 1 (Real.exp (logMix a v n (B n w))) ∂μ) =
      ∫ z, f n z ∂gaussianReal 0 1 := by
    let g := fun x => min 1 (Real.exp (logMix a v n x))
    have hg : Measurable g := by unfold g logMix;fun_prop
    have hs : (gaussianReal 0 1).map (fun z => Real.sqrt (n:ℝ)*z) = gaussianReal 0 n := by
      rw [gaussianReal_map_const_mul]
      simp
    change (∫ w, g (B n w) ∂μ) = _
    rw [← integral_map (hB.aemeasurable n) hg.aestronglyMeasurable,
        (hB.hasLaw_eval n).map_eq,← hs,integral_map (by fun_prop) hg.aestronglyMeasurable]
  simp_rw [he]
  have h : Tendsto (fun n => ∫ z, f n z ∂gaussianReal 0 1) atTop
      (𝓝 (∫ _z, (0:ℝ) ∂gaussianReal 0 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold f logMix
      fun_prop
    · exact integrable_const _
    · intro n
      refine ae_of_all _ (fun z => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
      exact min_le_left _ _
    · refine ae_of_all _ (fun z => ?_)
      have ht := (tendsto_const_nhds (x := (1:ℝ))).min
        (Real.tendsto_exp_atBot.comp (logMix_limit a v hv hne z))
      simpa only [f,Function.comp_apply,min_eq_right zero_le_one] using ht
  simpa using h

private theorem cutoff_super {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}
    (hm : Martingale M F μ) :
    Supermartingale (fun t w => min 1 (M t w)) F μ := by
  have h := (((martingale_const F μ (1:ℝ)).neg.submartingale).sup hm.neg.submartingale).neg
  have he : -( -(fun (_ : ℝ≥0) (_ : Ω) => (1:ℝ)) ⊔ -M) = fun t w => min 1 (M t w) := by
    funext t w
    simp [neg_sup]
  rw [← he]
  exact h

private theorem tail_bound {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}
    (hm : Martingale M F μ) (hp : ∀ t w, 0 < M t w)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => M t w))
    (ht : Tendsto (fun n : ℕ => ∫ w, min 1 (M n w) ∂μ) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) (h1 : ε ≤ 1) (β : ℝ) (hb : 0 < β) (hb' : β < 1) :
    μ {w | ¬ ∀ᶠ t in atTop, M t w < ε} ≤ ENNReal.ofReal β := by
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (mul_pos he hb))).exists
  let G : Filtration ℝ≥0 m := ⟨fun t => F (n+t),
    (fun _ _ h => F.mono (by gcongr)), fun _ => F.le _⟩
  let X := fun (t : ℝ≥0) w => min 1 (M (n+t) w)
  have hs := cutoff_super hm
  have hx : Supermartingale X G μ :=
    ⟨fun t => hs.1 _, fun i j hij => hs.2.1 _ _ (add_le_add_right hij _), fun t => hs.2.2 _⟩
  have hn' : (∫ w, X ⊥ w ∂μ)/β ≤ ε := by
    rw [div_le_iff₀ hb]
    simpa [X,NNReal.bot_eq_zero] using hn.le
  have hpos (t : ℝ≥0) (w : Ω) : 0 < X t w := lt_min zero_lt_one (hp _ _)
  have he₀ : 0 < ∫ w, X ⊥ w ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun w => (hpos _ w).le) (hx.integrable _)]
    have hu : Function.support (X ⊥) = Set.univ := by
      ext w
      exact iff_of_true (hpos ⊥ w).ne' (Set.mem_univ _)
    rw [hu,measure_univ]
    exact zero_lt_one
  have hr : ∀ᵐ w ∂μ, ∀ t, ContinuousWithinAt (fun u => X u w) (Set.Ici t) t := by
    filter_upwards [hc] with w hw t
    exact (continuous_const.min (hw.comp (continuous_const.add continuous_id))).continuousWithinAt
  refine le_trans (measure_mono ?_) (whitehouse_lemma_A_1 μ G X hx
    (fun t => ae_of_all _ (fun w => (hpos t w).le)) hr he₀ β hb hb')
  intro w hw
  change ¬ ∀ᶠ t in atTop, M t w < ε at hw
  rw [eventually_atTop] at hw
  push Not at hw
  obtain ⟨t,hnt,hmt⟩ := hw n
  refine ⟨t-n,hn'.trans ?_⟩
  unfold X
  rw [add_tsub_cancel_of_le hnt]
  exact le_min h1 hmt

private theorem vanishing {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}
    (hm : Martingale M F μ) (hp : ∀ t w, 0 < M t w)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => M t w))
    (ht : Tendsto (fun n : ℕ => ∫ w, min 1 (M n w) ∂μ) atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, Tendsto (fun t => M t w) atTop (𝓝 0) := by
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have h : ∀ᵐ w ∂μ, ∀ n, ∀ᶠ t in atTop, M t w < ε n := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hu : Tendsto (fun i => ENNReal.ofReal (ε i)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl
    apply ge_of_tendsto hu
    filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact tail_bound hm hp hc ht (ε n) (he n) (hsmall n) (ε i) (he i) hi
  filter_upwards [h] with w hw
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun t => hb.trans (hp _ _),?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hb)).exists
  exact (hw n).mono (fun t h => h.trans hn)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)
    (a v : ℝ) (hv : 0 ≤ v) (hne : a ≠ 0 ∨ 0 < v) :
    ∃ B' : ℝ≥0 → Ω → ℝ, (∀ᵐ w ∂μ, ∀ t, B' t w = B t w) ∧
    let L := fun (t : ℝ≥0) (w : Ω) =>
      (2*a*B' t w + v*(B' t w)^2 - a^2*(t : ℝ))/(2*(1+v*(t : ℝ))) -
        Real.log (1+v*(t : ℝ))/2
    (∀ᵐ w ∂μ, L 0 w = 0) ∧
    (∀ᵐ w ∂μ, Continuous (fun t => L t w)) ∧
    (∀ᵐ w ∂μ, Tendsto (fun t => Real.exp (L t w)) atTop (𝓝 0)) ∧
    ∃ F : Filtration ℝ≥0 m, Martingale (fun t w => Real.exp (L t w)) F μ := by
  obtain ⟨Y,he,hm,hY⟩ := brownian_version hB
  refine ⟨Y,he,?_⟩
  let L := fun t w => logMix a v t (Y t w)
  have hc : ∀ᵐ w ∂μ, Continuous (fun t => L t w) := by
    filter_upwards [hY.cont] with w hw
    have hp (t : ℝ≥0) : 0 < 1+v*(t:ℝ) := by positivity
    unfold L logMix
    fun_prop (disch := intro t; positivity)
  obtain ⟨F,hf⟩ := M_martingale hY hm a v hv
  refine ⟨?_,hc,?_,F,hf⟩
  · filter_upwards [hY.eval_zero_ae_eq_zero] with w hw
    simp [hw]
  · exact vanishing hf (fun _ _ => Real.exp_pos _) (hc.mono fun _ h => Real.continuous_exp.comp h)
      (expectation_limit hY a v hv hne)
