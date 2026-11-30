-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.U_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:18:59.859772+00:00
-- url     : https://prove2.me/submissions/8695b909-eda4-4a63-b0aa-4b66d1e0ccf7

import Theorems.hex_5a.hex_e3.Thm_PeskirShiryaev_AmericanPut_markov_shift
import Theorems.hex_5a.hex_ae.Thm_PeskirShiryaev_AmericanPut_optional_sampling_closed
import Theorems.hex_1d.hex_ef.Thm_PeskirShiryaev_AmericanPut_U_continuousOn

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

theorem usamp_B_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0) :
    Measurable[M.filtration s] (M.B s) :=
  (Filtration.stronglyAdapted_natural (u := M.B) M.measurable s).measurable

theorem usamp_B_meas_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u s : ℝ≥0) (h : u ≤ s) :
    Measurable[M.filtration s] (M.B u) :=
  (usamp_B_meas M u).mono (M.filtration.mono h) le_rfl

theorem usamp_stock_pos {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {x : ℝ} (hx : 0 < x)
    (s : ℝ≥0) (ω : Ω) : 0 < M.stock x s ω :=
  mul_pos hx (Real.exp_pos _)

theorem usamp_B_joint {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    Measurable (fun p : ℝ × Ω => M.B p.1.toNNReal p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (u : ℝ) (ω : Ω) => M.B u.toNNReal ω)
    (fun ω => (M.continuous ω).comp continuous_real_toNNReal) (fun _ => (M.measurable _).measurable)

theorem usamp_B_joint_s {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace ℝ Ω _ (M.filtration s)) _
      (fun p : ℝ × Ω => M.B (min p.1.toNNReal s) p.2) :=
  @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ _ _ _ _ _ _ _ _ _ (M.filtration s)
    (fun (u : ℝ) (ω : Ω) => M.B (min u.toNNReal s) ω)
    (fun ω => (M.continuous ω).comp (continuous_real_toNNReal.min continuous_const))
    (fun _ => usamp_B_meas_le M _ s (min_le_right _ _))

theorem usamp_meas_interval {Ω : Type*} (m : MeasurableSpace Ω) (F : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable (fun ω => ∫ u in a..b, F u ω) := by
  simp only [intervalIntegral]
  exact (hF.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioc a b))).measurable.sub
    (hF.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioc b a))).measurable

theorem usamp_UT {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) (y : ℝ) :
    M.U c M.T y = M.payoff y := by
  have := M.probability
  simp only [Model.U, sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero, Real.toNNReal_zero]
  rw [integral_congr_ae (g := fun _ => M.payoff y)]
  · simp
  · filter_upwards [M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [Model.stock, hω]

theorem usamp_markov {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) (x : ℝ) (A : Set Ω)
    (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, f (M.stock x (s + v) ω) ∂M.P =
      ∫ ω in A, (∫ ω', f (M.stock (M.stock x s ω) v ω') ∂M.P) ∂M.P := by
  have hY : Measurable[M.filtration s] (M.stock x s) := by
    unfold Model.stock
    have := usamp_B_meas M s
    fun_prop
  have hΦ : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) =>
      f (p.1 * Real.exp (M.sigma * p.2 v + (M.r - M.sigma ^ 2 / 2) * (v : ℝ)))) := by
    have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.2 v) := (measurable_pi_apply v).comp measurable_snd
    fun_prop
  have h := markov_shift M s _ hΦ C (fun p => hC _) (M.stock x s) hY A hA
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext ω
    congr 1
    simp only [Model.stock, NNReal.coe_add]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rfl

theorem usamp_gen_meas {Ω : Type*} (m : MeasurableSpace Ω) (b : ℝ × Ω → ℝ) (hb : Measurable b)
    (k : ℝ → ℝ) (hk : Measurable k) (c : ℝ → ℝ) (hc : Measurable c) (t r x σ γ : ℝ) :
    Measurable (fun p : ℝ × Ω => Real.exp (-r * p.1) *
      Set.indicator {q : ℝ × Ω | x * Real.exp (σ * b q + γ * k q.1) ≤ c (t + q.1)}
        (fun _ => (1 : ℝ)) p) := by
  have hS : MeasurableSet {q : ℝ × Ω | x * Real.exp (σ * b q + γ * k q.1) ≤ c (t + q.1)} := by
    apply measurableSet_le
    · have : Measurable (fun q : ℝ × Ω => k q.1) := hk.comp measurable_fst
      fun_prop
    · exact hc.comp (measurable_const.add measurable_fst)
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
    (measurable_const.indicator hS)

theorem usamp_ind_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) :
    Measurable (fun p : ℝ × Ω => Real.exp (-M.r * p.1) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal p.2 ≤ c (t + v)} (fun _ => (1 : ℝ)) p.1) :=
  usamp_gen_meas _ _ (usamp_B_joint M) (fun u => (u.toNNReal : ℝ))
    (measurable_subtype_coe.comp measurable_real_toNNReal) c hc t M.r x M.sigma
    (M.r - M.sigma ^ 2 / 2)

theorem usamp_ii {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) volume a b := by
  have hm : Measurable (fun u => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) :=
    (usamp_ind_meas M c hc t x).comp (measurable_id.prodMk measurable_const)
  refine IntervalIntegrable.mono_fun' (g := fun u => Real.exp (-M.r * u))
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-M.r * u))).intervalIntegrable a b)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  split_ifs <;> simp [(Real.exp_pos _).le]

theorem usamp_R_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (t x : ℝ) (ω : Ω) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ u in a..b, Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u| ≤ |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun u => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ?_
  · simpa using h
  intro u hu
  have hu0 : 0 ≤ u := by
    rcases Set.mem_uIoc.mp hu with h | h <;> linarith [h.1, h.2]
  have he : Real.exp (-M.r * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [M.r_pos]
  simp only [Set.indicator, Set.mem_ofPred_eq, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  split_ifs <;> simp [mul_nonneg M.r_pos.le hu0]

theorem usamp_R_meas_s {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (s : ℝ≥0) :
    Measurable[M.filtration s] (fun ω => ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) := by
  have hb := usamp_B_joint_s M s
  have hk : Measurable (fun u : ℝ => ((min u.toNNReal s : ℝ≥0) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_real_toNNReal.min measurable_const)
  have hF := usamp_gen_meas (M.filtration s) (fun p => M.B (min p.1.toNNReal s) p.2) hb _ hk c hc
    t M.r x M.sigma (M.r - M.sigma ^ 2 / 2)
  have hI := usamp_meas_interval (M.filtration s) (fun u ω => Real.exp (-M.r * u) *
    Set.indicator {q : ℝ × Ω | x * Real.exp (M.sigma * M.B (min q.1.toNNReal s) q.2 +
      (M.r - M.sigma ^ 2 / 2) * ((min q.1.toNNReal s : ℝ≥0) : ℝ)) ≤ c (t + q.1)}
      (fun _ => (1 : ℝ)) (u, ω)) hF 0 s
  have e : (fun ω => ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) =
      (fun ω => ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
    Set.indicator {q : ℝ × Ω | x * Real.exp (M.sigma * M.B (min q.1.toNNReal s) q.2 +
      (M.r - M.sigma ^ 2 / 2) * ((min q.1.toNNReal s : ℝ≥0) : ℝ)) ≤ c (t + q.1)}
      (fun _ => (1 : ℝ)) (u, ω)) := by
    funext ω
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg s)] at hu
    have hmin : min u.toNNReal s = u.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)
    simp only [Set.indicator, Set.mem_ofPred_eq, Model.stock, hmin]
    congr 1
  rw [e]
  exact hI

theorem usamp_g_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t : ℝ) (s : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => ∫ ω', (Set.Iic (c (t + p.1))).indicator (fun _ => (1 : ℝ))
      (M.stock p.2 (p.1 - s).toNNReal ω') ∂M.P) := by
  have hB : Measurable (fun q : (ℝ × ℝ) × Ω => M.B (q.1.1 - s).toNNReal q.2) :=
    (usamp_B_joint M).comp ((measurable_fst.fst.sub_const _).prodMk measurable_snd)
  have hk : Measurable (fun q : (ℝ × ℝ) × Ω => (((q.1.1 - s).toNNReal : ℝ≥0) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_real_toNNReal.comp (measurable_fst.fst.sub_const _))
  have hS : MeasurableSet {q : (ℝ × ℝ) × Ω |
      M.stock q.1.2 (q.1.1 - s).toNNReal q.2 ≤ c (t + q.1.1)} := by
    apply measurableSet_le
    · unfold Model.stock
      fun_prop
    · exact hc.comp (measurable_const.add measurable_fst.fst)
  have := M.probability
  have := ((measurable_const (a := (1 : ℝ))).indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := M.P)
  convert this.measurable using 1
  funext p
  congr 1

theorem usamp_h_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (v : ℝ≥0) :
    Measurable (fun y => ∫ ω', M.payoff (M.stock y v ω') ∂M.P) := by
  have hB : Measurable (fun q : ℝ × Ω => M.B v q.2) := (M.measurable v).measurable.comp measurable_snd
  have hmeas : Measurable (Function.uncurry (fun y ω' => M.payoff (M.stock y v ω'))) := by
    simp only [Function.uncurry_def, Model.payoff, Model.stock]
    fun_prop
  have := M.probability
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

theorem usamp_PW {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) (t : ℝ)
    (ht : t ≤ M.T) (s : ℝ≥0) (hs : s ≤ (M.T - t).toNNReal) (y : ℝ) :
    Real.exp (-M.r * s) * M.U c (t + s) y =
      Real.exp (-M.r * ((M.T - t).toNNReal : ℝ)) *
        (∫ ω', M.payoff (M.stock y ((M.T - t).toNNReal - s) ω') ∂M.P) +
      M.r * M.K * ∫ u in (s : ℝ)..((M.T - t).toNNReal : ℝ), Real.exp (-M.r * u) *
        ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
          (M.stock y (u - s).toNNReal ω') ∂M.P := by
  have := M.probability
  set H := (M.T - t).toNNReal with hHdef
  have hH : (H : ℝ) = M.T - t := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  have hTs : M.T - (t + s) = (H : ℝ) - s := by rw [hH]; ring
  have hHs : ((H : ℝ) - s).toNNReal = H - s := by rw [← NNReal.coe_sub hs, Real.toNNReal_coe]
  have hg : ∀ u, ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
      (M.stock y (u - s).toNNReal ω') ∂M.P =
      (M.P {ω' | M.stock y (u - s).toNNReal ω' ≤ c (t + u)}).toReal := by
    intro u
    have hm : MeasurableSet {ω' | M.stock y (u - s).toNNReal ω' ≤ c (t + u)} := by
      apply measurableSet_le _ measurable_const
      unfold Model.stock
      have := (M.measurable ((u - s).toNNReal)).measurable
      fun_prop
    rw [← measureReal_def, ← integral_indicator_one hm]
    congr 1
  have hsub : ∫ u in (s : ℝ)..(H : ℝ), Real.exp (-M.r * u) *
        ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
          (M.stock y (u - s).toNNReal ω') ∂M.P =
      Real.exp (-M.r * s) * ∫ u in (0 : ℝ)..((H : ℝ) - s), Real.exp (-M.r * u) *
        (M.P {ω | M.stock y u.toNNReal ω ≤ c (t + s + u)}).toReal := by
    have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := (H : ℝ) - s)
      (fun u => Real.exp (-M.r * u) * ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
          (M.stock y (u - s).toNNReal ω') ∂M.P) (s : ℝ)
    simp only [zero_add, sub_add_cancel] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    rw [hg, add_sub_cancel_right, show t + (u + s) = t + s + u by ring,
      show -M.r * (u + s) = -M.r * s + -M.r * u by ring, Real.exp_add]
    ring
  simp only [Model.U]
  rw [hTs, hHs, hsub]
  have he : Real.exp (-M.r * H) = Real.exp (-M.r * s) * Real.exp (-M.r * ((H : ℝ) - s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  ring

theorem usamp_exp_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-M.r * u) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith [M.r_pos]

theorem usamp_int_bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

theorem usamp_prod_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a b : ℝ) (ha : 0 ≤ a) (F : ℝ × Ω → ℝ) (hF : Measurable F)
    (hF1 : ∀ p : ℝ × Ω, 0 ≤ p.1 → |F p| ≤ 1) :
    Integrable F ((volume.restrict (Set.Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine Integrable.of_bound hF.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂((volume.restrict (Set.Ioc a b)).prod μ), p.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h1] with p hp
  rw [Real.norm_eq_abs]
  exact hF1 p (by linarith [hp.1])

theorem usamp_payoff_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (z : ℝ) (hz : 0 ≤ z) :
    |M.payoff z| ≤ M.K := by
  unfold Model.payoff
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) M.K_pos.le

theorem usamp_h_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (hy : 0 < y)
    (v : ℝ≥0) : |∫ ω', M.payoff (M.stock y v ω') ∂M.P| ≤ M.K := by
  have := M.probability
  have h := norm_integral_le_of_norm_le_const (μ := M.P) (C := M.K)
    (f := fun ω' => M.payoff (M.stock y v ω')) (Filter.Eventually.of_forall fun ω' => by
      rw [Real.norm_eq_abs]; exact usamp_payoff_bound M _ (usamp_stock_pos M hy v ω').le)
  simpa using h

theorem usamp_g_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (a y : ℝ) (v : ℝ≥0) :
    |∫ ω', (Set.Iic a).indicator (fun _ => (1 : ℝ)) (M.stock y v ω') ∂M.P| ≤ 1 := by
  have := M.probability
  have h := norm_integral_le_of_norm_le_const (μ := M.P) (C := 1)
    (f := fun ω' => (Set.Iic a).indicator (fun _ => (1 : ℝ)) (M.stock y v ω'))
    (Filter.Eventually.of_forall fun ω' => by
      simp only [Set.indicator]; split_ifs <;> simp)
  simpa using h

theorem usamp_J_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t : ℝ) (s : ℝ≥0) (a b : ℝ) :
    Measurable (fun y => ∫ u in a..b, Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock y (u - s).toNNReal ω') ∂M.P) :=
  usamp_meas_interval inferInstance (fun u y => Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock y (u - s).toNNReal ω') ∂M.P)
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (usamp_g_meas M c hc t s)) a b

theorem usamp_J_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (t : ℝ) (s : ℝ≥0) (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ u in a..b, Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock y (u - s).toNNReal ω') ∂M.P| ≤ |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun u => Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock y (u - s).toNNReal ω') ∂M.P) ?_
  · simpa using h
  intro u hu
  have hu0 : 0 ≤ u := by
    rcases Set.mem_uIoc.mp hu with h | h <;> linarith [h.1, h.2]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_one₀ (usamp_exp_le M u hu0) (abs_nonneg _) (usamp_g_bound M _ _ _)

theorem usamp_R_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x a b : ℝ) :
    Measurable (fun ω => ∫ u in a..b, Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) :=
  usamp_meas_interval inferInstance (fun u ω => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u)
    (usamp_ind_meas M c hc t x) a b

theorem usamp_T1 {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (hx : 0 < x)
    (s v : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, M.payoff (M.stock x (s + v) ω) ∂M.P =
      ∫ ω in A, (∫ ω', M.payoff (M.stock (M.stock x s ω) v ω') ∂M.P) ∂M.P := by
  have h := usamp_markov M s v (fun y => M.payoff (max y 0))
    (by unfold Model.payoff; fun_prop) M.K
    (fun y => usamp_payoff_bound M _ (le_max_right _ _)) x A hA
  calc ∫ ω in A, M.payoff (M.stock x (s + v) ω) ∂M.P
      = ∫ ω in A, M.payoff (max (M.stock x (s + v) ω) 0) ∂M.P := by
        congr 1; funext ω; rw [max_eq_left (usamp_stock_pos M hx _ _).le]
    _ = _ := h
    _ = _ := by
        congr 1; funext ω; congr 1; funext ω'
        rw [max_eq_left (usamp_stock_pos M (usamp_stock_pos M hx s ω) v ω').le]

theorem usamp_T3 {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (s : ℝ≥0) (b : ℝ) (hsb : (s : ℝ) ≤ b) (A : Set Ω)
    (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, (∫ u in (s : ℝ)..b, Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ∂M.P =
    ∫ ω in A, (∫ u in (s : ℝ)..b, Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock (M.stock x s ω) (u - s).toNNReal ω') ∂M.P) ∂M.P := by
  have := M.probability
  have hXs : Measurable (M.stock x s) := by
    unfold Model.stock; have := (M.measurable s).measurable; fun_prop
  have hs0 : (0 : ℝ) ≤ s := s.2
  have I1 : Integrable (Function.uncurry fun u ω => Real.exp (-M.r * u) *
      Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u)
      ((volume.restrict (Set.uIoc (s : ℝ) b)).prod (M.P.restrict A)) := by
    rw [Set.uIoc_of_le hsb]
    refine usamp_prod_int _ _ _ hs0 _ (usamp_ind_meas M c hc t x) (fun p hp => ?_)
    have he := usamp_exp_le M p.1 hp
    simp only [Function.uncurry_def, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp [mul_nonneg M.r_pos.le hp]
  have I2 : Integrable (Function.uncurry fun u ω => Real.exp (-M.r * u) *
      ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
        (M.stock (M.stock x s ω) (u - s).toNNReal ω') ∂M.P)
      ((volume.restrict (Set.uIoc (s : ℝ) b)).prod (M.P.restrict A)) := by
    rw [Set.uIoc_of_le hsb]
    refine usamp_prod_int _ _ _ hs0 _ ?_ (fun p hp => ?_)
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        ((usamp_g_meas M c hc t s).comp (measurable_fst.prodMk (hXs.comp measurable_snd)))
    · simp only [Function.uncurry_def]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ (usamp_exp_le M p.1 hp) (abs_nonneg _) (usamp_g_bound M _ _ _)
  rw [← intervalIntegral_integral_swap I1, ← intervalIntegral_integral_swap I2]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hsb] at hu
  simp only
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have hsplit : u.toNNReal = s + (u - s).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith [hu.1]),
      Real.coe_toNNReal _ (by linarith [hu.1])]
    ring
  have hm := usamp_markov M s (u - s).toNNReal ((Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator measurableSet_Iic) 1
    (fun y => by simp only [Set.indicator]; split_ifs <;> simp) x A hA
  rw [← hsplit] at hm
  rw [← hm]
  congr 1

theorem usamp_KM {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (ht : t ≤ M.T) (hx : 0 < x) (s : ℝ≥0)
    (hs : s ≤ (M.T - t).toNNReal) (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, (Real.exp (-M.r * s) * M.U c (t + s) (M.stock x s ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ∂M.P =
    ∫ ω in A, (Real.exp (-M.r * ((M.T - t).toNNReal : ℝ)) *
        M.payoff (M.stock x (M.T - t).toNNReal ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..((M.T - t).toNNReal : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ∂M.P := by
  have := M.probability
  have hXs : Measurable (M.stock x s) := by
    unfold Model.stock; have := (M.measurable s).measurable; fun_prop
  set H := (M.T - t).toNNReal with hHdef
  have hXH : Measurable (M.stock x H) := by
    unfold Model.stock; have := (M.measurable H).measurable; fun_prop
  have hsH : (s : ℝ) ≤ H := NNReal.coe_le_coe.mpr hs
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hH0 : (0 : ℝ) ≤ H := H.2
  have e1 : ∀ ω, (Real.exp (-M.r * s) * M.U c (t + s) (M.stock x s ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) =
      Real.exp (-M.r * (H : ℝ)) *
        (∫ ω', M.payoff (M.stock (M.stock x s ω) (H - s) ω') ∂M.P) +
      M.r * M.K * (∫ u in (s : ℝ)..(H : ℝ), Real.exp (-M.r * u) *
        ∫ ω', (Set.Iic (c (t + u))).indicator (fun _ => (1 : ℝ))
          (M.stock (M.stock x s ω) (u - s).toNNReal ω') ∂M.P) +
      M.r * M.K * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u := by
    intro ω
    rw [usamp_PW M c t ht s hs]
  have e2 : ∀ ω, (Real.exp (-M.r * (H : ℝ)) * M.payoff (M.stock x H ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(H : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) =
      Real.exp (-M.r * (H : ℝ)) * M.payoff (M.stock x H ω) +
      M.r * M.K * (∫ u in (s : ℝ)..(H : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) +
      M.r * M.K * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u := by
    intro ω
    rw [← intervalIntegral.integral_add_adjacent_intervals (usamp_ii M c hc t x ω 0 s)
      (usamp_ii M c hc t x ω s H)]
    ring
  simp only [e1, e2]
  have i1 := (usamp_int_bdd (M.P.restrict A) _ ((usamp_h_meas M (H - s)).comp hXs) M.K
    (fun ω => usamp_h_bound M _ (usamp_stock_pos M hx s ω) _)).const_mul (Real.exp (-M.r * (H : ℝ)))
  have i2 := (usamp_int_bdd (M.P.restrict A) _ ((usamp_J_meas M c hc t s s H).comp hXs) |(H : ℝ) - s|
    (fun ω => usamp_J_bound M c t s _ s H hs0 hH0)).const_mul (M.r * M.K)
  have i3 := (usamp_int_bdd (M.P.restrict A) _ (usamp_R_meas M c hc t x 0 s) |(s : ℝ) - 0|
    (fun ω => usamp_R_bound M c t x ω 0 s le_rfl hs0)).const_mul (M.r * M.K)
  have j1 := (usamp_int_bdd (M.P.restrict A) (fun ω => M.payoff (M.stock x H ω))
    (by unfold Model.payoff; fun_prop) M.K
    (fun ω => usamp_payoff_bound M _ (usamp_stock_pos M hx H ω).le)).const_mul
      (Real.exp (-M.r * (H : ℝ)))
  have j2 := (usamp_int_bdd (M.P.restrict A) _ (usamp_R_meas M c hc t x s H) |(H : ℝ) - s|
    (fun ω => usamp_R_bound M c t x ω s H hs0 hH0)).const_mul (M.r * M.K)
  simp only [Function.comp_def] at i1 i2
  rw [integral_add ?_ i3, integral_add i1 i2, integral_add ?_ i3,
    integral_add j1 j2]
  simp only [integral_const_mul]
  rw [usamp_T3 M c hc t x s H hsH A hA]
  have hT1 := usamp_T1 M x hx s (H - s) A hA
  rw [add_tsub_cancel_of_le hs] at hT1
  rw [hT1]
  · exact j1.add j2
  · exact i1.add i2

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (hcc : Set.Countable {s | ¬ ContinuousAt c s})
    (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ (M.T - t).toNNReal)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    M.U c t x = ∫ ω, (Real.exp (-M.r * τ ω) * M.U c (t + τ ω) (M.stock x (τ ω) ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ∂M.P := by
  have := M.probability
  obtain ⟨ht0, htT⟩ := ht
  set H := (M.T - t).toNNReal with hHdef
  have hH : (H : ℝ) = M.T - t := Real.coe_toNNReal _ (sub_nonneg.mpr htT)
  have hH0 : (0 : ℝ) ≤ H := H.2
  obtain ⟨N, hN⟩ : ∃ N : ℝ≥0 → Ω → ℝ, N = fun s ω =>
      Real.exp (-M.r * ((min s H : ℝ≥0) : ℝ)) *
        M.U c (t + ((min s H : ℝ≥0) : ℝ)) (M.stock x (min s H) ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..((min s H : ℝ≥0) : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u :=
    ⟨_, rfl⟩
  have hNs : ∀ s, s ≤ H → N s = fun ω => Real.exp (-M.r * (s : ℝ)) *
        M.U c (t + (s : ℝ)) (M.stock x s ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u := by
    intro s hs
    rw [hN]
    funext ω
    simp only [min_eq_left hs]
  have hcont : ∀ ω, ContinuousOn (fun s => N s ω) (Set.Iic H) := by
    intro ω
    apply Continuous.continuousOn
    have hm : Continuous (fun s : ℝ≥0 => ((min s H : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.min continuous_const)
    have hB : Continuous (fun s : ℝ≥0 => M.B (min s H) ω) :=
      (M.continuous ω).comp (continuous_id.min continuous_const)
    have hU := (U_continuousOn M c hc hcc).comp_continuous
      (f := fun s : ℝ≥0 => (t + ((min s H : ℝ≥0) : ℝ), M.stock x (min s H) ω))
      (by unfold Model.stock; fun_prop) (fun s => by
        refine ⟨⟨?_, ?_⟩, usamp_stock_pos M hx _ ω⟩
        · have : (0 : ℝ) ≤ ((min s H : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
          simp only; linarith
        · have : ((min s H : ℝ≥0) : ℝ) ≤ H := NNReal.coe_le_coe.mpr (min_le_right _ _)
          simp only; linarith)
    have hR := (intervalIntegral.continuous_primitive (fun a b => usamp_ii M c hc t x ω a b) 0).comp hm
    rw [hN]
    exact ((Real.continuous_exp.comp (continuous_const.mul hm)).mul hU).add (continuous_const.mul hR)
  have hadapt : ∀ s, s ≤ H → Measurable[M.filtration s] (N s) := by
    intro s hs
    rw [hNs s hs]
    have hsT : t + (s : ℝ) ∈ Set.Icc 0 M.T := by
      have : (s : ℝ) ≤ H := NNReal.coe_le_coe.mpr hs
      constructor <;> [linarith [s.2]; linarith]
    have hφ : Continuous (fun z : ℝ => M.U c (t + s) (Real.exp z)) :=
      (U_continuousOn M c hc hcc).comp_continuous (f := fun z : ℝ => (t + (s : ℝ), Real.exp z))
        (by fun_prop) (fun z => ⟨hsT, Real.exp_pos z⟩)
    have e : (fun ω => M.U c (t + s) (M.stock x s ω)) = (fun z => M.U c (t + s) (Real.exp z)) ∘
        (fun ω => Real.log x + (M.sigma * M.B s ω + (M.r - M.sigma ^ 2 / 2) * s)) := by
      funext ω
      simp only [Function.comp, Model.stock, Real.exp_add, Real.exp_log hx]
    have hlin : Measurable[M.filtration s]
        (fun ω => Real.log x + (M.sigma * M.B s ω + (M.r - M.sigma ^ 2 / 2) * s)) := by
      have := usamp_B_meas M s
      fun_prop
    have hUm : Measurable[M.filtration s] (fun ω => M.U c (t + s) (M.stock x s ω)) := by
      rw [e]; exact hφ.measurable.comp hlin
    exact (hUm.const_mul _).add ((usamp_R_meas_s M c hc t x s).const_mul _)
  have hint : ∀ s, s ≤ H → Integrable (N s) M.P := by
    intro s hs
    have hsH : (s : ℝ) ≤ H := NNReal.coe_le_coe.mpr hs
    have hs0 : (0 : ℝ) ≤ s := s.2
    refine usamp_int_bdd M.P _ ((hadapt s hs).mono (M.filtration.le s) le_rfl)
      (M.K + M.r * M.K * |(H : ℝ) - s| + M.r * M.K * |(s : ℝ) - 0|) (fun ω => ?_)
    rw [hNs s hs]
    simp only
    rw [usamp_PW M c t htT s hs, ← hHdef]
    have b1 := usamp_h_bound M _ (usamp_stock_pos M hx s ω) (H - s)
    have b2 := usamp_J_bound M c t s (M.stock x s ω) s H hs0 hH0
    have b3 := usamp_R_bound M c t x ω 0 s le_rfl hs0
    have he := usamp_exp_le M H hH0
    have hrK : 0 ≤ M.r * M.K := (mul_pos M.r_pos M.K_pos).le
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul (Real.exp _), abs_mul (M.r * M.K), abs_mul (M.r * M.K), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hrK]
    have k1 : Real.exp (-M.r * (H : ℝ)) * |∫ ω', M.payoff (M.stock (M.stock x s ω) (H - s) ω') ∂M.P|
        ≤ M.K := by
      calc _ ≤ 1 * M.K := mul_le_mul he b1 (abs_nonneg _) zero_le_one
        _ = M.K := one_mul _
    have k2 := mul_le_mul_of_nonneg_left b2 hrK
    have k3 := mul_le_mul_of_nonneg_left b3 hrK
    linarith
  have hmart : ∀ s, s ≤ H → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, N s ω ∂M.P = ∫ ω in A, N H ω ∂M.P := by
    intro s hs A hA
    rw [hNs s hs, hNs H le_rfl]
    have hTT : t + (H : ℝ) = M.T := by rw [hH]; ring
    simp only [hTT, usamp_UT]
    exact usamp_KM M c hc t x htT hx s hs A hA
  have hos := optional_sampling_closed M N H hcont hadapt hint hmart τ hτ hopt
  have e1 : (fun ω => N (τ ω) ω) = fun ω => Real.exp (-M.r * τ ω) *
      M.U c (t + τ ω) (M.stock x (τ ω) ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u := by
    funext ω
    rw [hN]
    simp only [min_eq_left (hτ ω)]
  rw [e1] at hos
  rw [hos]
  have h0 := hmart 0 (zero_le : (0 : ℝ≥0) ≤ H) Set.univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h0
  rw [← h0, hNs 0 (zero_le : (0 : ℝ≥0) ≤ H)]
  rw [integral_congr_ae (g := fun _ => M.U c t x)]
  · simp
  · filter_upwards [M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [Model.stock, hω]
