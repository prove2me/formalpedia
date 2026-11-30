-- Prove2me | solution 1 for OnlineSteinitz.Reduction.gaussian_vector_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:32.712973+00:00
-- url     : https://prove2.me/submissions/78810ced-0ae6-48a4-8669-ad57d5caf786

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OnlineSteinitz.Reduction.ProbAux

/-- Product formula for nonnegative integrals over a finite product of standard Gaussians. -/
theorem lintegral_gauss_prod {d : ℕ} (f : Fin d → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ g, ∏ i, f i (g i) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) =
      ∏ i, ∫⁻ x, f i x ∂(gaussianReal 0 1) := by
  have hind : iIndepFun (fun i (ω : Fin d → ℝ) => f i (ω i))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    iIndepFun_pi (X := f) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).lintegral_comp (hf i)

theorem lintegral_exp_mul_gauss (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a)
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  congr 1
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simp only [mgf, id] at this
  rw [this]
  congr 1
  push_cast
  ring

theorem lintegral_exp_sq_gauss :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂(gaussianReal 0 1) ≤ 2 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 2 / 4))))]
  have hpt : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 4))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · push_cast; ring
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _)
    (Filter.Eventually.of_forall (fun x => by positivity))]
  rw [integral_const_mul, integral_gaussian]
  have key : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 4)) = Real.sqrt 2 := by
    rw [show Real.pi / (1 / 4) = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num) (2 * Real.pi)]
    have : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp
  rw [key]
  have : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc ENNReal.ofReal (Real.sqrt 2) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
    _ = 2 := by simp


/-- Gaussian direction vector. -/
noncomputable def gdir {d : ℕ} (t : ℝ) (g : Fin d → ℝ) : Vec d := WithLp.toLp 2 (t • g)

theorem inner_gdir {d : ℕ} (t : ℝ) (g : Fin d → ℝ) (y : Vec d) :
    inner ℝ (gdir t g) y = ∑ i, (t * y i) * g i := by
  simp only [gdir, PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp
  ring

theorem norm_sq_gdir {d : ℕ} (t : ℝ) (g : Fin d → ℝ) :
    ‖gdir t g‖ ^ 2 = ∑ i, t ^ 2 * (g i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [gdir, mul_pow]

theorem measurable_gdir {d : ℕ} (t : ℝ) : Measurable (gdir (d := d) t) := by
  unfold gdir
  fun_prop

theorem lintegral_exp_inner_gdir {d : ℕ} (t : ℝ) (y : Vec d) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (inner ℝ (gdir t g) y))
        ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp (t ^ 2 * ‖y‖ ^ 2 / 2)) := by
  have hpt : ∀ g : Fin d → ℝ, ENNReal.ofReal (Real.exp (inner ℝ (gdir t g) y)) =
      ∏ i, ENNReal.ofReal (Real.exp ((t * y i) * g i)) := by
    intro g
    rw [inner_gdir, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [hpt]
  rw [lintegral_gauss_prod (fun i x => ENNReal.ofReal (Real.exp ((t * y i) * x)))
    (fun i => by fun_prop)]
  simp_rw [lintegral_exp_mul_gauss]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem lintegral_exp_norm_gdir {d : ℕ} (t : ℝ) (K : ℝ) (htK : K ^ 2 * t ^ 2 = 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (K ^ 2 * ‖gdir t g‖ ^ 2 / 2))
        ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) ≤ 2 ^ d := by
  have hpt : ∀ g : Fin d → ℝ, ENNReal.ofReal (Real.exp (K ^ 2 * ‖gdir t g‖ ^ 2 / 2)) =
      ∏ i, ENNReal.ofReal (Real.exp ((g i) ^ 2 / 4)) := by
    intro g
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
      norm_sq_gdir, Finset.mul_sum, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc K ^ 2 * (t ^ 2 * g i ^ 2) / 2 = (K ^ 2 * t ^ 2) * g i ^ 2 / 2 := by ring
      _ = g i ^ 2 / 4 := by rw [htK]; ring
  simp_rw [hpt]
  rw [lintegral_gauss_prod (fun _ x => ENNReal.ofReal (Real.exp (x ^ 2 / 4)))
    (fun i => by fun_prop)]
  calc ∏ i : Fin d, ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂(gaussianReal 0 1)
      ≤ ∏ _i : Fin d, (2 : ENNReal) := Finset.prod_le_prod' (fun i _ => lintegral_exp_sq_gauss)
    _ = 2 ^ d := by simp

end OnlineSteinitz.Reduction.ProbAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.ProbAux

theorem solution {d : ℕ} {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (X : α → Vec d) (hX : Measurable X) (K : ℝ) (hK : 0 < K)
    (hmgf : ∀ θ : Vec d, ∫⁻ a, ENNReal.ofReal (Real.exp (inner ℝ θ (X a))) ∂P ≤
      ENNReal.ofReal (Real.exp (K ^ 2 * ‖θ‖ ^ 2 / 2)))
    (s : ℝ) (hs : 0 < s) :
    P {a | 2 * K * Real.sqrt (d + s) < ‖X a‖} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  set γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1) with hγ
  set t : ℝ := (Real.sqrt 2 * K)⁻¹ with ht
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htK : K ^ 2 * t ^ 2 = 1 / 2 := by
    rw [ht, inv_pow, mul_pow, hs2]; field_simp
  -- exponential moment of the squared norm
  set F : α → ENNReal := fun a => ENNReal.ofReal (Real.exp (t ^ 2 * ‖X a‖ ^ 2 / 2)) with hF
  have hjoint : Measurable (fun p : α × (Fin d → ℝ) =>
      ENNReal.ofReal (Real.exp (inner ℝ (gdir t p.2) (X p.1)))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    exact Measurable.inner ((measurable_gdir t).comp measurable_snd) (hX.comp measurable_fst)
  have hFbound : ∫⁻ a, F a ∂P ≤ 2 ^ d := by
    calc ∫⁻ a, F a ∂P
        = ∫⁻ a, ∫⁻ g, ENNReal.ofReal (Real.exp (inner ℝ (gdir t g) (X a))) ∂γ ∂P := by
          congr 1; funext a; rw [hF, lintegral_exp_inner_gdir]
      _ = ∫⁻ g, ∫⁻ a, ENNReal.ofReal (Real.exp (inner ℝ (gdir t g) (X a))) ∂P ∂γ :=
          lintegral_lintegral_swap hjoint.aemeasurable
      _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (K ^ 2 * ‖gdir t g‖ ^ 2 / 2)) ∂γ :=
          lintegral_mono (fun g => hmgf (gdir t g))
      _ ≤ 2 ^ d := lintegral_exp_norm_gdir t K htK
  have hFm : Measurable F := by
    simp only [hF]; fun_prop
  -- Markov
  have hsub : {a | 2 * K * Real.sqrt (d + s) < ‖X a‖} ⊆
      {a | ENNReal.ofReal (Real.exp (d + s)) ≤ F a} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ 2 * K * Real.sqrt (d + s) := by positivity
    have h1 : (2 * K * Real.sqrt (d + s)) ^ 2 ≤ ‖X a‖ ^ 2 := by
      apply pow_le_pow_left₀ h0 ha.le
    have h2 : (2 * K * Real.sqrt (d + s)) ^ 2 = 4 * K ^ 2 * (d + s) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h2] at h1
    have : t ^ 2 * ‖X a‖ ^ 2 / 2 ≥ t ^ 2 * (4 * K ^ 2 * (d + s)) / 2 := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    calc (d : ℝ) + s = t ^ 2 * (4 * K ^ 2 * (d + s)) / 2 := by
          rw [show t ^ 2 * (4 * K ^ 2 * (d + s)) / 2 = 2 * (K ^ 2 * t ^ 2) * (d + s) by ring, htK]
          ring
      _ ≤ _ := this
  calc P {a | 2 * K * Real.sqrt (d + s) < ‖X a‖}
      ≤ P {a | ENNReal.ofReal (Real.exp (d + s)) ≤ F a} := measure_mono hsub
    _ ≤ (∫⁻ a, F a ∂P) / ENNReal.ofReal (Real.exp (d + s)) :=
        meas_ge_le_lintegral_div hFm.aemeasurable (by simp [Real.exp_pos])
          ENNReal.ofReal_ne_top
    _ ≤ 2 ^ d / ENNReal.ofReal (Real.exp (d + s)) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (-s)) := by
        rw [ENNReal.div_le_iff (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have h2d : (2 : ENNReal) ^ d = ENNReal.ofReal (2 ^ d) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp
        rw [h2d]
        apply ENNReal.ofReal_le_ofReal
        rw [show -s + (d + s) = (d : ℝ) by ring, ← Real.exp_one_pow]
        apply pow_le_pow_left₀ (by norm_num)
        have := Real.exp_one_gt_d9
        linarith
