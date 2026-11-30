-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.exp_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:22.737496+00:00
-- url     : https://prove2.me/submissions/c8cea33d-b12f-4fe7-a82f-d64006965550

import Theorems.hex_5a.hex_ae.Thm_PeskirShiryaev_AmericanPut_optional_sampling_closed

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

theorem expS_B_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0) :
    Measurable[M.filtration s] (M.B s) :=
  (Filtration.stronglyAdapted_natural (u := M.B) M.measurable s).measurable

theorem expS_int_exp {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (a : ℝ) (s : ℝ≥0) :
    Integrable (fun ω => Real.exp (a * M.B s ω)) M.P := by
  have := M.probability
  rw [← mgf_pos_iff, mgf_gaussianReal (M.brownian.toIsPreBrownianReal.hasLaw_eval s).map_eq]
  exact Real.exp_pos _

theorem expS_indep {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s T0 : ℝ≥0) (hs : s ≤ T0)
    (f : Ω → ℝ) (hf : Measurable[M.filtration s] f) (g : ℝ → ℝ) (hg : Measurable g) :
    IndepFun f (fun ω => g (M.B T0 ω - M.B s ω)) M.P := by
  have hI := (M.brownian.toIsPreBrownianReal.indepFun_shift s).symm
  rw [IndepFun_iff_Indep] at hI ⊢
  have h1 : MeasurableSpace.comap f inferInstance ≤
      MeasurableSpace.comap (fun ω (t : Set.Iic s) => M.B t ω) inferInstance := by
    rw [← Filtration.natural_eq_comap M.B M.measurable s]
    exact hf.comap_le
  have h2 : MeasurableSpace.comap (fun ω => g (M.B T0 ω - M.B s ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) => M.B (s + t) ω - M.B s ω) inferInstance := by
    have e : (fun ω => g (M.B T0 ω - M.B s ω)) =
        (fun w : ℝ≥0 → ℝ => g (w (T0 - s))) ∘ (fun ω (t : ℝ≥0) => M.B (s + t) ω - M.B s ω) := by
      ext ω; simp [add_tsub_cancel_of_le hs]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((hg.comp (measurable_pi_apply _)).comap_le)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hI h2) h1

theorem expS_mart {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s T0 : ℝ≥0)
    (hs : s ≤ T0) (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, Real.exp (-M.r * (s : ℝ)) * M.stock x s ω ∂M.P =
      ∫ ω in A, Real.exp (-M.r * (T0 : ℝ)) * M.stock x T0 ω ∂M.P := by
  have := M.probability
  set g : ℝ → ℝ := fun d => Real.exp (M.sigma * d - M.sigma ^ 2 * ((T0 : ℝ) - s) / 2) with hgdef
  have hg : Measurable g := by fun_prop
  have hZs : Measurable[M.filtration s]
      (fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω) := by
    unfold Model.stock
    have := expS_B_meas M s
    fun_prop
  have hle : M.filtration s ≤ ‹MeasurableSpace Ω› := M.filtration.le s
  have hf : Measurable[M.filtration s]
      (A.indicator (fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω)) :=
    hZs.indicator hA
  have hind := expS_indep M s T0 hs _ hf g hg
  have hpt : ∀ ω, Real.exp (-M.r * (T0 : ℝ)) * M.stock x T0 ω =
      (Real.exp (-M.r * (s : ℝ)) * M.stock x s ω) * g (M.B T0 ω - M.B s ω) := by
    intro ω
    simp only [Model.stock, hgdef]
    have key : ∀ a b c : ℝ, Real.exp a * (x * Real.exp b) * Real.exp c = x * Real.exp (a + b + c) := by
      intro a b c; rw [Real.exp_add, Real.exp_add]; ring
    rw [key, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hEg : ∫ ω, g (M.B T0 ω - M.B s ω) ∂M.P = 1 := by
    have hL := M.brownian.toIsPreBrownianReal.hasLaw_sub T0 s
    have hm := mgf_gaussianReal hL.map_eq M.sigma
    have hv : ((nndist T0.1 s.1 : ℝ≥0) : ℝ) = (T0 : ℝ) - s := by
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs))]
      rfl
    rw [hv] at hm
    simp only [hgdef, sub_eq_add_neg (M.sigma * _), Real.exp_add]
    rw [integral_mul_const]
    unfold mgf at hm
    simp only [Pi.sub_apply] at hm
    rw [hm, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]; ring
  rw [← integral_indicator (hle _ hA), ← integral_indicator (hle _ hA)]
  have e2 : A.indicator (fun ω => Real.exp (-M.r * (T0 : ℝ)) * M.stock x T0 ω) =
      fun ω => A.indicator (fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω) ω *
        g (M.B T0 ω - M.B s ω) := by
    ext ω
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h]; exact hpt ω
    · simp [h]
  rw [e2, hind.integral_fun_mul_eq_mul_integral (hf.mono hle le_rfl).aestronglyMeasurable
    ((hg.comp ((M.measurable T0).measurable.sub (M.measurable s).measurable))).aestronglyMeasurable]
  rw [hEg, mul_one]

theorem expS_int {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Integrable (fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω) M.P := by
  have e : (fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω) = fun ω =>
      (Real.exp (-M.r * (s : ℝ)) * x * Real.exp ((M.r - M.sigma ^ 2 / 2) * (s : ℝ))) *
        Real.exp (M.sigma * M.B s ω) := by
    ext ω; simp only [Model.stock, Real.exp_add]; ring
  rw [e]
  exact (expS_int_exp M _ s).const_mul _

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (T0 : ℝ≥0)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Real.exp (-M.r * τ ω) * M.stock x (τ ω) ω ∂M.P = x := by
  have := M.probability
  set Y : ℝ≥0 → Ω → ℝ := fun s ω =>
    Real.exp (-M.r * ((min s T0 : ℝ≥0) : ℝ)) * M.stock x (min s T0) ω with hY
  have hYs : ∀ s, s ≤ T0 → Y s = fun ω => Real.exp (-M.r * (s : ℝ)) * M.stock x s ω := by
    intro s hs; simp only [hY, min_eq_left hs]
  have hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0) := by
    intro ω
    apply Continuous.continuousOn
    have hc : Continuous (fun s : ℝ≥0 => M.B (min s T0) ω) :=
      (M.continuous ω).comp (continuous_id.min continuous_const)
    simp only [hY, Model.stock]
    fun_prop
  have hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s) := by
    intro s hs
    rw [hYs s hs]
    unfold Model.stock
    have := expS_B_meas M s
    fun_prop
  have hint : ∀ s, s ≤ T0 → Integrable (Y s) M.P := by
    intro s hs; rw [hYs s hs]; exact expS_int M x s
  have hmart : ∀ s, s ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s ω ∂M.P = ∫ ω in A, Y T0 ω ∂M.P := by
    intro s hs A hA
    rw [hYs s hs, hYs T0 le_rfl]
    exact expS_mart M x s T0 hs A hA
  have hos := PeskirShiryaev.AmericanPut.optional_sampling_closed M Y T0 hcont hadapt hint hmart
    τ hτ hopt
  have e1 : (fun ω => Y (τ ω) ω) = fun ω => Real.exp (-M.r * τ ω) * M.stock x (τ ω) ω := by
    ext ω; simp only [hY, min_eq_left (hτ ω)]
  rw [e1] at hos
  rw [hos]
  have h0 := hmart 0 (by simp) Set.univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h0
  rw [← h0, hYs 0 (by simp)]
  have hae := M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [integral_congr_ae (g := fun _ => x)]
  · simp
  · filter_upwards [hae] with ω hω
    simp [Model.stock, hω]
