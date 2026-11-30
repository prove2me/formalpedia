-- Prove2me | solution 1 for IncoherentPurity.Adaptive.adaptive_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:01:35.792487+00:00
-- url     : https://prove2.me/submissions/851fbcfd-471d-4fd9-b172-00c8edd7f162

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_a2.hex_5f.Thm_IncoherentPurity_Adaptive_uniform_povm_moments

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-! ## Basic random quantities -/

def avrN {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) : ℝ :=
  ((prelim v - ρ) * (prelim v - ρ)).trace.re
def avrA {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) : ℝ := (ρ * prelim v).trace.re
def avrB {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) : ℝ :=
  (ρ * (prelim v * prelim v)).trace.re
def avrP {d n : ℕ} (v : Fin n → Fin d → ℂ) : ℝ := powerSum (prelim v) 2


/-! ## Measurability of the second-stage kernel -/

lemma avrM_basisProb_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  unfold basisProb
  have h := (ρ.2.1.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i)
  rw [← Matrix.star_eq_conjTranspose] at h
  exact (Complex.nonneg_iff.mp h).1

lemma avrM_basisProb_sum {d : ℕ} (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  rw [← Complex.re_sum]
  change (Matrix.trace (star U.val * ρ.val * U.val)).re = 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (Matrix.mem_unitaryGroup_iff.mp U.2),
    Matrix.one_mul, ρ.2.2, Complex.one_re]

instance avr_obs_prob {d : ℕ} (ρ : State d) (A : Op d) :
    IsProbabilityMeasure (observableLaw ρ.val A) := by
  unfold observableLaw
  split_ifs with h
  · constructor
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => avrM_basisProb_nonneg ρ _ i),
      avrM_basisProb_sum, ENNReal.ofReal_one]
  · infer_instance

lemma avrM_aeval_diagonal {d : ℕ} (v : Fin d → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (diagonal (fun i => (v i : ℂ))) q
      = diagonal (fun i => ((q.eval (v i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.diagonal_add]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, Matrix.diagonal_pow, Algebra.algebraMap_eq_smul_one,
]
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]

lemma avrM_spectral_poly {d : ℕ} (ρ : Op d) (A : Op d) (h : A.IsHermitian) (q : Polynomial ℝ) :
    ∑ i, basisProb ρ h.eigenvectorUnitary i * q.eval (h.eigenvalues i)
      = (ρ * Polynomial.aeval A q).trace.re := by
  have hA : A = (h.eigenvectorUnitary : Op d) * diagonal (fun i => (h.eigenvalues i : ℂ))
      * star (h.eigenvectorUnitary : Op d) := by
    conv_lhs => rw [h.spectral_theorem]
    rfl
  have hc : Polynomial.aeval A q = (h.eigenvectorUnitary : Op d) *
      Polynomial.aeval (diagonal (fun i => (h.eigenvalues i : ℂ))) q
      * star (h.eigenvectorUnitary : Op d) := by
    conv_lhs => rw [hA]
    exact Polynomial.aeval_algHom_apply
      ((Unitary.conjStarAlgAut ℝ (Op d) h.eigenvectorUnitary).toAlgEquiv.toAlgHom) _ q
  rw [hc, avrM_aeval_diagonal]
  set U : Op d := (h.eigenvectorUnitary : Op d)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold basisProb
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, Complex.re_mul_ofReal]
  rfl

/-- Spectral average `Σ_i p_i φ(λ_i)` (zero off the Hermitian set). -/
def avrM_G {d : ℕ} (ρ : Op d) (φ : ℝ → ℝ) (A : Op d) : ℝ := by
  classical
  exact if h : A.IsHermitian then
    ∑ i, basisProb ρ h.eigenvectorUnitary i * φ (h.eigenvalues i) else 0

lemma avrM_herm_meas {d : ℕ} : MeasurableSet {A : Op d | A.IsHermitian} := by
  apply IsClosed.measurableSet
  exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id

lemma avrM_G_poly_meas {d : ℕ} (ρ : Op d) (q : Polynomial ℝ) :
    Measurable (avrM_G ρ (fun x => q.eval x)) := by
  classical
  have : avrM_G ρ (fun x => q.eval x)
      = fun A => if A.IsHermitian then (ρ * Polynomial.aeval A q).trace.re else 0 := by
    funext A
    unfold avrM_G
    split_ifs with h
    · exact avrM_spectral_poly ρ A h q
    · rfl
  rw [this]
  have hc : Continuous (fun A : Op d => (ρ * Polynomial.aeval A q).trace.re) := by fun_prop
  exact Measurable.ite avrM_herm_meas hc.measurable measurable_const

lemma avrM_G_lim {d : ℕ} (ρ : Op d) (φs : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (hconv : ∀ x, Filter.Tendsto (fun k => φs k x) Filter.atTop (nhds (φ x)))
    (hm : ∀ k, Measurable (avrM_G ρ (φs k))) : Measurable (avrM_G ρ φ) := by
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun A => ?_)
  unfold avrM_G
  split_ifs with h
  · exact tendsto_finsetSum _ fun i _ => (hconv _).const_mul _
  · exact tendsto_const_nhds

lemma avrM_G_cont_meas {d : ℕ} (ρ : Op d) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Measurable (avrM_G ρ φ) := by
  have hq : ∀ k : ℕ, ∃ q : Polynomial ℝ, ∀ x ∈ Set.Icc (-(k : ℝ)) k,
      |q.eval x - φ x| < 1 / ((k : ℝ) + 1) :=
    fun k => exists_polynomial_near_of_continuousOn _ _ φ hφ.continuousOn _ (by positivity)
  choose q hq using hq
  refine avrM_G_lim ρ (fun k x => (q k).eval x) φ (fun x => ?_) (fun k => avrM_G_poly_meas ρ (q k))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max |x| (1 / ε))
  refine ⟨N, fun k hk => ?_⟩
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hx : x ∈ Set.Icc (-(k : ℝ)) k := by
    rw [Set.mem_Icc, ← abs_le]
    linarith [le_max_left |x| (1 / ε)]
  rw [Real.dist_eq]
  refine (hq k x hx).trans ?_
  have h1 : 1 / ε < (k : ℝ) + 1 := by linarith [le_max_right |x| (1 / ε)]
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at h1
  linarith

lemma avrM_G_ind_meas {d : ℕ} (ρ : Op d) (t : ℝ) :
    Measurable (avrM_G ρ (fun x => if x ≤ t then 1 else 0)) := by
  refine avrM_G_lim ρ (fun j x => max 0 (min 1 (1 - ((j : ℝ) + 1) * (x - t)))) _ (fun x => ?_)
    (fun j => avrM_G_cont_meas ρ _ (by fun_prop))
  by_cases hx : x ≤ t
  · simp only [hx, if_true]
    refine tendsto_const_nhds.congr (fun j => ?_)
    have : 0 ≤ ((j : ℝ) + 1) * (t - x) := mul_nonneg (by positivity) (by linarith)
    rw [min_eq_left (by nlinarith), max_eq_right zero_le_one]
  · simp only [hx, if_false]
    push Not at hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - t))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N, fun j hj => ?_⟩)
    have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hxt : 0 < x - t := by linarith
    have h1 : 1 < ((j : ℝ) + 1) * (x - t) := by
      rw [div_lt_iff₀ hxt] at hN
      nlinarith
    symm
    exact max_eq_left (min_le_of_right_le (by linarith))

lemma avrM_obs_Iic_meas {d : ℕ} (ρ : State d) (t : ℝ) :
    Measurable (fun A : Op d => observableLaw ρ.val A (Set.Iic t)) := by
  classical
  have : (fun A : Op d => observableLaw ρ.val A (Set.Iic t)) = fun A =>
      if A.IsHermitian then ENNReal.ofReal (avrM_G ρ.val (fun x => if x ≤ t then 1 else 0) A)
      else (Measure.dirac (0 : ℝ)) (Set.Iic t) := by
    funext A
    unfold observableLaw avrM_G
    split_ifs with h
    · simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iic]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (avrM_basisProb_nonneg ρ _ i)
        (by split_ifs <;> norm_num))]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h.eigenvalues i ≤ t
      · simp [hi]
      · simp [hi]
    · rfl
  rw [this]
  exact Measurable.ite avrM_herm_meas (avrM_G_ind_meas ρ.val t).ennreal_ofReal measurable_const

lemma avrM_obs_meas {d : ℕ} (ρ : State d) :
    Measurable (fun A : Op d => observableLaw ρ.val A) :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (borel_eq_generateFrom_Iic ℝ)
    isPiSystem_Iic (by
      rintro _ ⟨t, rfl⟩
      exact avrM_obs_Iic_meas ρ t)

lemma avr_obs_kernel_meas {d : ℕ} (ρ : State d) (m : ℕ) :
    Measurable (fun A : Op d => Measure.pi (fun _ : Fin m => observableLaw ρ.val A)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    Measure.measurable_coe (show MeasurableSet (s i) from hs i (Set.mem_univ i)) |>.comp (avrM_obs_meas ρ)

/-! ## Support and integrability -/

lemma avr_prelim_cont {d n : ℕ} : Continuous (prelim (d := d) (n := n)) := by
  unfold prelim shadow outer
  fun_prop

lemma avr_alg {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) :
    2 * avrA ρ v - avrP v = powerSum ρ 2 - avrN ρ v := by
  simp only [avrA, avrP, avrN, powerSum, sq, sub_mul, mul_sub, trace_sub, Complex.sub_re]
  rw [trace_mul_comm (prelim v) ρ]
  ring

lemma avr_ae_unit {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    ∀ᵐ u ∂(uniformLaw H ρ.val), ∑ a, star (u a) * u a = 1 := by
  have key : ∀ᵐ u ∂(pureHaar H), ∑ a, star (u a) * u a = 1 := by
    unfold pureHaar
    rw [dif_pos hd]
    have hcont : Continuous (fun U : Unitary d => fun i => (U.val) i ⟨0, hd⟩) :=
      continuous_pi fun i => (continuous_apply _).comp ((continuous_apply i).comp
        continuous_subtype_val)
    rw [ae_map_iff hcont.measurable.aemeasurable]
    · refine ae_of_all _ (fun U => ?_)
      have h := U.2
      rw [Matrix.mem_unitaryGroup_iff'] at h
      have := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
      simpa [Matrix.mul_apply, Matrix.star_apply] using this
    · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  exact (withDensity_absolutelyContinuous _ _).ae_le key

lemma avr_unit_norm_le {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun a => ?_)
  have h1 : ∑ b, ‖u b‖ ^ 2 = 1 := by
    have : ((∑ b, ‖u b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hu]; push_cast
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Complex.conj_mul']; rfl
    exact_mod_cast this
  have h2 : ‖u a‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun b => ‖u b‖ ^ 2) (fun b _ => by positivity)
      (Finset.mem_univ a)
  nlinarith [norm_nonneg (u a)]

lemma avr_cont_integrable_one {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d)
    {F : Type*} [NormedAddCommGroup F] (f : (Fin d → ℂ) → F) (hf : Continuous f) :
    Integrable f (uniformLaw H ρ.val) := by
  obtain ⟨hν, -⟩ := uniform_povm_moments hd H ρ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [avr_ae_unit hd H ρ] with u hu
  exact hC u (by simpa using avr_unit_norm_le u hu)

lemma avr_cont_integrable_pi {d n : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d)
    {F : Type*} [NormedAddCommGroup F] (f : (Fin n → Fin d → ℂ) → F) (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin n => uniformLaw H ρ.val) := by
  obtain ⟨hν, -⟩ := uniform_povm_moments hd H ρ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → Fin d → ℂ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  have hall : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val),
      ∀ i, ∑ a, star (v i a) * v i a = 1 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => uniformLaw H ρ.val) (i := i)).eventually (avr_ae_unit hd H ρ)
  filter_upwards [hall] with v hv
  refine hC v ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => avr_unit_norm_le _ (hv i))

lemma avr_cont_integrable {d n : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d)
    (f : (Fin n → Fin d → ℂ) → ℝ) (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin n => uniformLaw H ρ.val) :=
  avr_cont_integrable_pi hd H ρ f hf

/-! ## Second stage: spectral measurement moments -/

lemma avrI_basisProb_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  unfold basisProb
  have hpsd : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := hpsd.diag_nonneg (i := i)
  exact (Complex.nonneg_iff.1 this).1

lemma avrI_moment {d : ℕ} (ρ : Op d) {A : Op d} (hA : A.IsHermitian) (k : ℕ) :
    ∑ i, basisProb ρ hA.eigenvectorUnitary i * hA.eigenvalues i ^ k = (ρ * A ^ k).trace.re := by
  have hs := hA.spectral_theorem
  set U := hA.eigenvectorUnitary
  have hD : (diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Op d) ^ k =
      diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) := by
    rw [diagonal_pow]; congr 1; funext i; simp
  have hAk : A ^ k = U.val * diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * star U.val := by
    conv_lhs => rw [hs]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, hD]
  rw [hAk]
  have : ρ * (U.val * diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * star U.val) =
      ρ * U.val * (diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * star U.val) := by
    simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (star U.val) ρ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum, basisProb]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_ofReal_mul]; ring

lemma avrI_obs_eq {d : ℕ} (ρ : Op d) {A : Op d} (hA : A.IsHermitian) :
    observableLaw ρ A = ∑ i, ENNReal.ofReal (basisProb ρ hA.eigenvectorUnitary i) •
      Measure.dirac (hA.eigenvalues i) := by
  unfold observableLaw; rw [dif_pos hA]

lemma avrI_obs_integrable {d : ℕ} (ρ : Op d) {A : Op d} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    Integrable g (observableLaw ρ A) := by
  rw [avrI_obs_eq _ hA, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma avrI_obs_integral {d : ℕ} (ρ : State d) {A : Op d} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ∫ x, g x ∂(observableLaw ρ.val A) =
      ∑ i, basisProb ρ.val hA.eigenvectorUnitary i * g (hA.eigenvalues i) := by
  rw [avrI_obs_eq _ hA, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (avrI_basisProb_nonneg ρ _ i),
      smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma avrI_pi_prod {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (F : Fin m → ℝ → ℝ) :
    ∫ y, ∏ s, F s (y s) ∂(Measure.pi fun _ : Fin m => ν) = ∏ s, ∫ t, F s t ∂ν :=
  integral_fintype_prod_eq_prod (E := fun _ => ℝ) F

lemma avrI_pi_prod_int {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (F : Fin m → ℝ → ℝ)
    (hF : ∀ s, Integrable (F s) ν) :
    Integrable (fun y : Fin m → ℝ => ∏ s, F s (y s)) (Measure.pi fun _ : Fin m => ν) :=
  Integrable.fintype_prod (E := ℝ) (f := F) (μ := fun _ => ν) hF

lemma avrI_pi_moments {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : ∀ g : ℝ → ℝ, Integrable g ν) :
    Integrable (fun y : Fin m → ℝ => ∑ j, y j) (Measure.pi fun _ => ν) ∧
    Integrable (fun y : Fin m → ℝ => (∑ j, y j) ^ 2) (Measure.pi fun _ => ν) ∧
    ∫ y, ∑ j, y j ∂(Measure.pi fun _ : Fin m => ν) = m * ∫ x, x ∂ν ∧
    ∫ y, (∑ j, y j) ^ 2 ∂(Measure.pi fun _ : Fin m => ν) =
      m * ∫ x, x ^ 2 ∂ν + ((m:ℝ) ^ 2 - m) * (∫ x, x ∂ν) ^ 2 := by
  classical
  set a := ∫ x, x ∂ν
  set b := ∫ x, x ^ 2 ∂ν
  -- single coordinate
  have h1 : ∀ j : Fin m, (fun y : Fin m → ℝ => y j) =
      fun y => ∏ s, (fun (s : Fin m) (t : ℝ) => if s = j then t else 1) s (y s) := by
    intro j; funext y; simp
  have h2 : ∀ j k : Fin m, (fun y : Fin m → ℝ => y j * y k) =
      fun y => ∏ s, (fun (s : Fin m) (t : ℝ) => (if s = j then t else 1) * (if s = k then t else 1)) s (y s) := by
    intro j k; funext y
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      if_true]
  have i1 : ∀ j : Fin m, Integrable (fun y : Fin m → ℝ => y j) (Measure.pi fun _ => ν) := by
    intro j; rw [h1 j]
    exact avrI_pi_prod_int ν (fun (s : Fin m) (t : ℝ) => if s = j then t else 1) (fun s => hint _)
  have i2 : ∀ j k : Fin m, Integrable (fun y : Fin m → ℝ => y j * y k) (Measure.pi fun _ => ν) := by
    intro j k; rw [h2 j k]
    exact avrI_pi_prod_int ν
      (fun (s : Fin m) (t : ℝ) => (if s = j then t else 1) * (if s = k then t else 1)) (fun s => hint _)
  have e1 : ∀ j : Fin m, ∫ y, y j ∂(Measure.pi fun _ => ν) = a := by
    intro j
    rw [show (∫ y, y j ∂(Measure.pi fun _ => ν)) = ∫ y, (fun y : Fin m → ℝ => y j) y ∂(Measure.pi fun _ => ν) from rfl,
      h1 j, avrI_pi_prod ν (fun (s : Fin m) (t : ℝ) => if s = j then t else 1)]
    rw [Finset.prod_eq_single j]
    · simp [a]
    · intro s _ hs; simp [hs]
    · simp
  have e2 : ∀ j k : Fin m, ∫ y, y j * y k ∂(Measure.pi fun _ => ν) = if j = k then b else a ^ 2 := by
    intro j k
    rw [show (∫ y, y j * y k ∂(Measure.pi fun _ => ν)) =
      ∫ y, (fun y : Fin m → ℝ => y j * y k) y ∂(Measure.pi fun _ => ν) from rfl,
      h2 j k, avrI_pi_prod ν
      (fun (s : Fin m) (t : ℝ) => (if s = j then t else 1) * (if s = k then t else 1))]
    split_ifs with hjk
    · subst hjk
      rw [Finset.prod_eq_single j]
      · simp [b, sq]
      · intro s _ hs; simp [hs]
      · simp
    · rw [Finset.prod_eq_mul j k hjk]
      · simp [hjk, Ne.symm hjk, a, sq]
      · intro s _ hs; simp [hs.1, hs.2]
      · simp
      · simp
  refine ⟨integrable_finsetSum _ (fun j _ => i1 j), ?_, ?_, ?_⟩
  · have : (fun y : Fin m → ℝ => (∑ j, y j) ^ 2) = fun y => ∑ j, ∑ k, y j * y k := by
      funext y; rw [sq, Finset.sum_mul_sum]
    rw [this]
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => i2 j k))
  · rw [integral_finsetSum _ (fun j _ => i1 j)]
    simp [e1]
  · have : (fun y : Fin m → ℝ => (∑ j, y j) ^ 2) = fun y => ∑ j, ∑ k, y j * y k := by
      funext y; rw [sq, Finset.sum_mul_sum]
    rw [this, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => i2 j k))]
    simp_rw [integral_finsetSum _ (fun k _ => i2 _ k), e2]
    have : ∀ j : Fin m, ∑ k : Fin m, (if j = k then b else a ^ 2) = b + ((m:ℝ) - 1) * a ^ 2 := by
      intro j
      rw [show (fun k : Fin m => if j = k then b else a ^ 2) =
          fun k => a ^ 2 + (if j = k then b - a ^ 2 else 0) by funext k; split_ifs <;> ring]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp; ring
    simp_rw [this]
    simp; ring

lemma avrI_shadow_herm {d : ℕ} (u : Fin d → ℂ) : (shadow u).IsHermitian := by
  unfold shadow
  refine IsHermitian.sub ?_ isHermitian_one
  ext i j
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

lemma avrI_prelim_herm {d n : ℕ} (v : Fin n → Fin d → ℂ) : (prelim v).IsHermitian := by
  unfold prelim
  ext i j
  have h : ∀ k, (shadow (v k))ᴴ = shadow (v k) := fun k => avrI_shadow_herm (v k)
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [star_smul, star_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have := congrFun (congrFun (h k) i) j
  simpa [Matrix.conjTranspose_apply] using this

lemma avr_inner {d n m : ℕ} (ρ : State d) (hm : 1 ≤ m) (v : Fin n → Fin d → ℂ) :
    Integrable (fun y => adaptiveEstimate (v, y))
      (Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))) ∧
    Integrable (fun y => adaptiveEstimate (v, y) ^ 2)
      (Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))) ∧
    ∫ y, adaptiveEstimate (v, y) ∂(Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))) =
      (2 * avrA ρ.val v - avrP v + ((d:ℝ)^2 + d - 1) / n) / (1 + 1 / (n:ℝ)) ∧
    ∫ y, adaptiveEstimate (v, y) ^ 2
        ∂(Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))) =
      ((2 * avrA ρ.val v - avrP v + ((d:ℝ)^2 + d - 1) / n) ^ 2 +
        4 * (avrB ρ.val v - avrA ρ.val v ^ 2) / m) / (1 + 1 / (n:ℝ)) ^ 2 := by
  have hA : (prelim v).IsHermitian := avrI_prelim_herm v
  set ν' := observableLaw ρ.val (prelim v) with hν'
  have hint : ∀ g : ℝ → ℝ, Integrable g ν' := avrI_obs_integrable _ hA
  obtain ⟨iS, iS2, eS, eS2⟩ := avrI_pi_moments (m := m) ν' hint
  have ha : ∫ x, x ∂ν' = avrA ρ.val v := by
    rw [avrI_obs_integral ρ hA (fun x => x)]
    have := avrI_moment ρ.val hA 1
    simp only [pow_one] at this
    rw [this]; rfl
  have hb : ∫ x, x ^ 2 ∂ν' = avrB ρ.val v := by
    rw [avrI_obs_integral ρ hA (fun x => x ^ 2), avrI_moment ρ.val hA 2, sq]; rfl
  rw [ha] at eS eS2
  rw [hb] at eS2
  set a := avrA ρ.val v
  set b := avrB ρ.val v
  set P := avrP (d := d) v
  set c : ℝ := 1 + 1 / (n:ℝ)
  set D : ℝ := (d:ℝ)^2 + d - 1
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hcpos : 0 < c := by positivity
  set α : ℝ := 2 / m / c
  set β : ℝ := (D / n - P) / c
  have hZ : (fun y : Fin m → ℝ => adaptiveEstimate (v, y)) = fun y => α * (∑ j, y j) + β := by
    funext y
    simp only [adaptiveEstimate, α, β, P, avrP, c, D]
    field_simp
    ring
  have hZ2 : (fun y : Fin m → ℝ => adaptiveEstimate (v, y) ^ 2) =
      fun y => α ^ 2 * (∑ j, y j) ^ 2 + (2 * α * β) * (∑ j, y j) + β ^ 2 := by
    funext y
    have : adaptiveEstimate (v, y) = α * (∑ j, y j) + β := congrFun hZ y
    rw [this]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hZ]; exact (iS.const_mul α).add (integrable_const β)
  · rw [hZ2]; exact ((iS2.const_mul _).add (iS.const_mul _)).add (integrable_const _)
  · rw [show (∫ y, adaptiveEstimate (v, y) ∂(Measure.pi fun _ : Fin m => ν')) =
      ∫ y, (fun y : Fin m → ℝ => adaptiveEstimate (v, y)) y ∂(Measure.pi fun _ : Fin m => ν') from rfl, hZ]
    rw [integral_add (iS.const_mul α) (integrable_const β), integral_const_mul, eS]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, α, β]
    field_simp
    ring
  · rw [show (∫ y, adaptiveEstimate (v, y) ^ 2 ∂(Measure.pi fun _ : Fin m => ν')) =
      ∫ y, (fun y : Fin m → ℝ => adaptiveEstimate (v, y) ^ 2) y ∂(Measure.pi fun _ : Fin m => ν')
      from rfl, hZ2]
    have h1 : Integrable (fun y : Fin m → ℝ => α ^ 2 * (∑ j, y j) ^ 2 + 2 * α * β * ∑ j, y j)
        (Measure.pi fun _ : Fin m => ν') := (iS2.const_mul _).add (iS.const_mul _)
    rw [integral_add h1 (integrable_const _),
      integral_add (iS2.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul,
      eS, eS2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, α, β]
    field_simp
    ring

/-! ## First stage: E[tr(ρ ρ̂²)] -/

/-! slot lemmas -/

lemma avrB_slot1 {d n : ℕ} (ν : Measure (Fin d → ℂ)) [IsProbabilityMeasure ν]
    (h : (Fin d → ℂ) → ℂ) (i : Fin n) :
    ∫ v, h (v i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ u, h u ∂ν := by
  classical
  have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ : Fin n => Fin d → ℂ)
    (μ := fun _ => ν) (fun s u => if s = i then h u else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.prod_eq_single i]
  · simp
  · intro s _ hs; simp [hs]
  · simp

lemma avrB_slot2 {d n : ℕ} (ν : Measure (Fin d → ℂ)) [IsProbabilityMeasure ν]
    (h0 h1 : (Fin d → ℂ) → ℂ) {i j : Fin n} (hij : i ≠ j) :
    ∫ v, h0 (v i) * h1 (v j) ∂(Measure.pi fun _ : Fin n => ν) = (∫ u, h0 u ∂ν) * ∫ u, h1 u ∂ν := by
  classical
  have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ : Fin n => Fin d → ℂ)
    (μ := fun _ => ν) (fun s u => (if s = i then h0 u else 1) * (if s = j then h1 u else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.prod_eq_mul i j hij]
  · simp [hij, Ne.symm hij]
  · intro s _ hs; simp [hs.1, hs.2]
  · simp
  · simp

lemma avrB_outer_sq {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    outer u * outer u = outer u := by
  ext i j
  simp only [outer, Matrix.mul_apply]
  calc ∑ k, u i * star (u k) * (u k * star (u j))
      = u i * star (u j) * ∑ k, star (u k) * u k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
    _ = u i * star (u j) := by rw [hu, mul_one]

lemma avrB_shadow_sq {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    shadow u * shadow u = ((d:ℂ) - 1) • shadow u + (d:ℂ) • (1 : Op d) := by
  unfold shadow
  have h := avrB_outer_sq u hu
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  split_ifs <;> ring

lemma avrB_EX {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (a b : Fin d) :
    ∫ u, shadow u a b ∂(uniformLaw H ρ.val) = ρ.val a b := by
  have h := (uniform_povm_moments hd H ρ).2.2.2.1
  have := congrFun (congrFun h a) b
  simpa using this

lemma avrB_ElinX {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (M : Op d) :
    ∫ u, (M * shadow u).trace ∂(uniformLaw H ρ.val) = (M * ρ.val).trace := by
  have hint := (uniform_povm_moments hd H ρ).2.1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum (f := fun a u => ∑ b, M a b * shadow u b a) _
    (fun a _ => integrable_finsetSum _ (fun b _ => (hint b a).const_mul _))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum (f := fun b u => M a b * shadow u b a) _
    (fun b _ => (hint b a).const_mul _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, avrB_EX hd H ρ]

lemma avrB_EX2 {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    ∫ u, (ρ.val * (shadow u * shadow u)).trace ∂(uniformLaw H ρ.val) =
      ((d:ℂ) - 1) * (ρ.val * ρ.val).trace + d := by
  have hν := (uniform_povm_moments hd H ρ).1
  have hint := (uniform_povm_moments hd H ρ).2.1
  have hae : ∀ᵐ u ∂(uniformLaw H ρ.val), (ρ.val * (shadow u * shadow u)).trace =
      ((d:ℂ) - 1) * (ρ.val * shadow u).trace + d := by
    filter_upwards [avr_ae_unit hd H ρ] with u hu
    rw [avrB_shadow_sq u hu, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      trace_add, trace_smul, trace_smul, ρ.2.2]
    simp
  rw [integral_congr_ae hae, integral_add, integral_const_mul, avrB_ElinX hd H ρ]
  · simp
  · exact (avr_cont_integrable_one hd H ρ _ (by unfold shadow outer; fun_prop)).const_mul _
  · exact integrable_const _

lemma avrB_cross {d n : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ v, (ρ.val * (shadow (v i) * shadow (v j))).trace ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val)
      = (ρ.val * (ρ.val * ρ.val)).trace := by
  have hν := (uniform_povm_moments hd H ρ).1
  have hc : ∀ (a b c : Fin d), Continuous fun v : Fin n → Fin d → ℂ =>
      ρ.val a b * (shadow (v i) b c * shadow (v j) c a) := by
    intro a b c; unfold shadow outer; fun_prop
  have hi : ∀ (a b c : Fin d), Integrable (fun v : Fin n → Fin d → ℂ =>
      ρ.val a b * (shadow (v i) b c * shadow (v j) c a))
      (Measure.pi fun _ : Fin n => uniformLaw H ρ.val) :=
    fun a b c => avr_cont_integrable_pi (F := ℂ) hd H ρ _ (hc a b c)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [integral_finsetSum]
  swap
  · intro a _
    refine integrable_finsetSum _ (fun b _ => ?_)
    refine integrable_finsetSum _ (fun c _ => ?_)
    exact hi a b c
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum]
  swap
  · intro b _
    refine integrable_finsetSum _ (fun c _ => ?_)
    exact hi a b c
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_finsetSum]
  swap
  · intro c _
    exact hi a b c
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [integral_const_mul]
  have := avrB_slot2 (n := n) (uniformLaw H ρ.val) (fun u => shadow u b c) (fun u => shadow u c a) hij
  rw [this, avrB_EX hd H ρ, avrB_EX hd H ρ]

lemma avrB_diag {d n : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (i : Fin n) :
    ∫ v, (ρ.val * (shadow (v i) * shadow (v i))).trace ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val)
      = ((d:ℂ) - 1) * (ρ.val * ρ.val).trace + d := by
  have hν := (uniform_povm_moments hd H ρ).1
  exact (avrB_slot1 (n := n) (uniformLaw H ρ.val) (fun u => (ρ.val * (shadow u * shadow u)).trace)
    i).trans (avrB_EX2 hd H ρ)

lemma avrB_T {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) :
    (ρ * (prelim v * prelim v)).trace =
      (1 / (n:ℂ)) ^ 2 * ∑ i, ∑ j, (ρ * (shadow (v i) * shadow (v j))).trace := by
  unfold prelim
  rw [smul_mul_smul_comm, Finset.sum_mul_sum, Matrix.mul_smul, trace_smul, Matrix.mul_sum,
    trace_sum]
  simp only [Matrix.mul_sum, trace_sum]
  rw [Complex.real_smul]
  push_cast
  ring

lemma avr_eig_sum {d : ℕ} (ρ : State d) (k : ℕ) :
    ∑ i, (ρ.2.1.1.eigenvalues i) ^ k = powerSum ρ.val k := by
  have := avrI_moment 1 ρ.2.1.1 k
  rw [Matrix.one_mul] at this
  rw [powerSum, ← this]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hU := (ρ.2.1.1.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff'] at hU
  simp [basisProb, hU]

lemma avr_P2_le_one {d : ℕ} (ρ : State d) : powerSum ρ.val 2 ≤ 1 := by
  have h1 := avr_eig_sum ρ 1
  have h2 := avr_eig_sum ρ 2
  have hP1 : powerSum ρ.val 1 = 1 := by simp [powerSum, ρ.2.2]
  have hnn : ∀ i, 0 ≤ ρ.2.1.1.eigenvalues i := fun i => ρ.2.1.eigenvalues_nonneg i
  simp only [pow_one] at h1
  have hle : ∀ i, ρ.2.1.1.eigenvalues i ≤ 1 := by
    intro i
    rw [← hP1, ← h1]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rw [← h2, ← hP1, ← h1]
  refine Finset.sum_le_sum (fun i _ => ?_)
  nlinarith [hnn i, hle i]

lemma avr_P3_nonneg {d : ℕ} (ρ : State d) : 0 ≤ powerSum ρ.val 3 := by
  rw [← avr_eig_sum ρ 3]
  exact Finset.sum_nonneg (fun i _ => pow_nonneg (ρ.2.1.eigenvalues_nonneg i) 3)

lemma avr_EB {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (H : HaarBasis d) (ρ : State d) :
    ∫ v, avrB ρ.val v ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val) ≤
      powerSum ρ.val 3 + 2 * (d:ℝ) / n := by
  classical
  have hν := (uniform_povm_moments hd H ρ).1
  set μ₁ := Measure.pi fun _ : Fin n => uniformLaw H ρ.val
  have hc : ∀ i j : Fin n, Continuous fun v : Fin n → Fin d → ℂ =>
      (ρ.val * (shadow (v i) * shadow (v j))).trace := by
    intro i j; unfold shadow outer; fun_prop
  have hi : ∀ i j : Fin n, Integrable (fun v : Fin n → Fin d → ℂ =>
      (ρ.val * (shadow (v i) * shadow (v j))).trace) μ₁ :=
    fun i j => avr_cont_integrable_pi (F := ℂ) hd H ρ _ (hc i j)
  have hTint : Integrable (fun v : Fin n → Fin d → ℂ => (ρ.val * (prelim v * prelim v)).trace) μ₁ :=
    avr_cont_integrable_pi (F := ℂ) hd H ρ _ (by
      have := avr_prelim_cont (d := d) (n := n); fun_prop)
  set A : ℂ := ((d:ℂ) - 1) * (ρ.val * ρ.val).trace + d
  set B : ℂ := (ρ.val * (ρ.val * ρ.val)).trace
  have hET : ∫ v, (ρ.val * (prelim v * prelim v)).trace ∂μ₁ =
      (1 / (n:ℂ)) ^ 2 * (n * A + ((n:ℂ) ^ 2 - n) * B) := by
    simp_rw [avrB_T]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro i _; exact integrable_finsetSum _ (fun j _ => hi i j)
    have : ∀ i : Fin n, ∫ v, ∑ j, (ρ.val * (shadow (v i) * shadow (v j))).trace ∂μ₁ =
        B * n + (A - B) := by
      intro i
      rw [integral_finsetSum]
      swap
      · intro j _; exact hi i j
      rw [show (∑ j, ∫ v, (ρ.val * (shadow (v i) * shadow (v j))).trace ∂μ₁) =
          ∑ j, (B + if i = j then A - B else 0) by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hij : i = j
        · subst hij; rw [avrB_diag hd H ρ i]; simp [A]
        · rw [avrB_cross hd H ρ hij]; simp [hij, B]]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp; ring
    simp_rw [this]
    simp; ring
  have hre : ∫ v, avrB ρ.val v ∂μ₁ = (∫ v, (ρ.val * (prelim v * prelim v)).trace ∂μ₁).re := by
    exact integral_re hTint
  rw [hre, hET]
  have hP2 : ((ρ.val * ρ.val).trace).re = powerSum ρ.val 2 := by simp [powerSum, sq]
  have hP3 : B.re = powerSum ρ.val 3 := by simp [B, powerSum, pow_three]
  have hP2le := avr_P2_le_one ρ
  have hP3nn := avr_P3_nonneg ρ
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hcast : (1 / (n:ℂ)) ^ 2 * (n * A + ((n:ℂ) ^ 2 - n) * B) =
      (((1 / (n:ℝ)) ^ 2 : ℝ) : ℂ) * ((((n:ℝ)) : ℂ) * ((((d:ℝ) - 1 : ℝ) : ℂ) *
        (ρ.val * ρ.val).trace + (((d:ℝ)) : ℂ)) + ((((n:ℝ) ^ 2 - n : ℝ)) : ℂ) * B) := by
    simp only [A]; push_cast; ring
  rw [hcast]
  simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  rw [hP2, hP3]
  have hd1' : (0:ℝ) ≤ (d:ℝ) - 1 := by linarith
  have k1 : ((d:ℝ) - 1) * powerSum ρ.val 2 ≤ (d:ℝ) - 1 := by nlinarith
  have k2 : (1 / (n:ℝ)) ^ 2 * (n * (((d:ℝ) - 1) * powerSum ρ.val 2 + d) +
      ((n:ℝ) ^ 2 - n) * powerSum ρ.val 3) =
      powerSum ρ.val 3 + ((((d:ℝ) - 1) * powerSum ρ.val 2 + d) - powerSum ρ.val 3) / n := by
    field_simp; ring
  rw [k2]
  have k3 : ((((d:ℝ) - 1) * powerSum ρ.val 2 + d) - powerSum ρ.val 3) / n ≤ 2 * (d:ℝ) / n := by
    apply div_le_div_of_nonneg_right _ hnpos.le
    linarith
  linarith

/-! ## First stage: fluctuations of ‖ρ̂ - ρ‖² -/

lemma avrV_shadow_apply {d : ℕ} (u : Fin d → ℂ) (a b : Fin d) :
    shadow u a b = ((d:ℂ)+1) * (u a * star (u b)) - if a = b then 1 else 0 := by
  simp [shadow, outer, Matrix.one_apply]

lemma avrV_shadow_cont {d : ℕ} : Continuous (fun u : Fin d → ℂ => shadow u) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp_rw [avrV_shadow_apply]
  fun_prop

lemma avrV_prod4 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {n : ℕ}
    (h0 h1 h2 h3 : Ω → ℂ) (i j k l : Fin n) :
    ∫ v, h0 (v i) * h1 (v j) * h2 (v k) * h3 (v l) ∂(Measure.pi fun _ : Fin n => ν) =
      ∏ s ∈ ({i, j, k, l} : Finset (Fin n)), ∫ u, (if s = i then h0 u else 1) *
        (if s = j then h1 u else 1) * (if s = k then h2 u else 1) *
        (if s = l then h3 u else 1) ∂ν := by
  classical
  have key : ∀ v : Fin n → Ω, h0 (v i) * h1 (v j) * h2 (v k) * h3 (v l) =
      ∏ s, ((if s = i then h0 (v s) else 1) * (if s = j then h1 (v s) else 1)
        * (if s = k then h2 (v s) else 1) * (if s = l then h3 (v s) else 1)) := by
    intro v
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod (fun s u => (if s = i then h0 u else 1) *
    (if s = j then h1 u else 1) * (if s = k then h2 u else 1) * (if s = l then h3 u else 1))]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro s _ hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

lemma avrV_slot4 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {n : ℕ}
    (h0 h1 h2 h3 : Ω → ℂ) (hm0 : ∫ u, h0 u ∂ν = 0) (hm1 : ∫ u, h1 u ∂ν = 0)
    (hm2 : ∫ u, h2 u ∂ν = 0) (hm3 : ∫ u, h3 u ∂ν = 0) (i j k l : Fin n) :
    ∫ v, h0 (v i) * h1 (v j) * h2 (v k) * h3 (v l) ∂(Measure.pi fun _ : Fin n => ν) =
      (if i = j ∧ j = k ∧ k = l then (∫ u, h0 u * h1 u * h2 u * h3 u ∂ν)
          - (∫ u, h0 u * h1 u ∂ν) * (∫ u, h2 u * h3 u ∂ν)
          - (∫ u, h0 u * h2 u ∂ν) * (∫ u, h1 u * h3 u ∂ν)
          - (∫ u, h0 u * h3 u ∂ν) * (∫ u, h1 u * h2 u ∂ν) else 0)
      + (if i = j ∧ k = l then (∫ u, h0 u * h1 u ∂ν) * (∫ u, h2 u * h3 u ∂ν) else 0)
      + (if i = k ∧ j = l then (∫ u, h0 u * h2 u ∂ν) * (∫ u, h1 u * h3 u ∂ν) else 0)
      + (if i = l ∧ j = k then (∫ u, h0 u * h3 u ∂ν) * (∫ u, h1 u * h2 u ∂ν) else 0) := by
  classical
  rw [avrV_prod4]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    subst_vars <;>
    simp_all [Finset.prod_insert, eq_comm] <;> ring

lemma avrV_slot2 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {n : ℕ}
    (h0 h1 : Ω → ℂ) (hm0 : ∫ u, h0 u ∂ν = 0) (i j : Fin n) :
    ∫ v, h0 (v i) * h1 (v j) ∂(Measure.pi fun _ : Fin n => ν) =
      if i = j then ∫ u, h0 u * h1 u ∂ν else 0 := by
  classical
  have := avrV_prod4 ν h0 h1 (fun _ => 1) (fun _ => 1) i j i i
  simp only [mul_one] at this
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Finset.prod_insert, hij, Ne.symm hij, hm0]

lemma avrV_sum4 {n : ℕ} (X Y Z W : ℂ) :
    ∑ q : Fin n × Fin n, ∑ q' : Fin n × Fin n,
      ((if q.1 = q.2 ∧ q.2 = q'.1 ∧ q'.1 = q'.2 then X else 0)
      + (if q.1 = q.2 ∧ q'.1 = q'.2 then Y else 0)
      + (if q.1 = q'.1 ∧ q.2 = q'.2 then Z else 0)
      + (if q.1 = q'.2 ∧ q.2 = q'.1 then W else 0)) = n * X + n^2 * (Y + Z + W) := by
  classical
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const]
  ring

lemma avrV_sum2 {n : ℕ} (X : ℂ) :
    ∑ q : Fin n × Fin n, (if q.1 = q.2 then X else 0) = n * X := by
  classical
  simp [Fintype.sum_prod_type]

lemma avrV_im_trace {d : ℕ} {A B : Op d} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have h1 : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have := congrArg Complex.im h1
  simp at this
  linarith

lemma avrV_im_trace1 {d : ℕ} {A : Op d} (hA : A.IsHermitian) : A.trace.im = 0 := by
  simpa using avrV_im_trace hA isHermitian_one

lemma avrV_tr_le {d : ℕ} (ρ : State d) {B : Op d} (hB : B.PosSemidef) :
    0 ≤ (ρ.val * B).trace.re ∧ (ρ.val * B).trace.re ≤ B.trace.re := by
  have hH : ρ.val.IsHermitian := ρ.2.1.isHermitian
  set V : Op d := (hH.eigenvectorUnitary : Op d) with hVdef
  have hV : V * star V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hV' : star V * V = 1 := mul_eq_one_comm.mp hV
  have hsp := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  set l := hH.eigenvalues
  have hl0 : ∀ i, 0 ≤ l i := ρ.2.1.eigenvalues_nonneg
  have hl1 : ∑ i, l i = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [ρ.2.2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  have hle : ∀ i, l i ≤ 1 := fun i => by
    rw [← hl1]; exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)
  set M : Op d := star V * B * V with hM
  have hMpsd : M.PosSemidef := by
    rw [hM, Matrix.star_eq_conjTranspose]; exact hB.conjTranspose_mul_mul_same V
  have hMd : ∀ i, 0 ≤ (M i i).re := fun i => (Complex.nonneg_iff.mp (hMpsd.diag_nonneg (i := i))).1
  have htr1 : (ρ.val * B).trace = (diagonal (fun i => (l i : ℂ)) * M).trace := by
    rw [hsp, hM]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rfl
  have htr2 : B.trace = M.trace := by
    rw [hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [htr1, htr2]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hl0 i) (hMd i)
  · exact Finset.sum_le_sum fun i _ => by nlinarith [hl0 i, hMd i, hle i]

lemma avrV_S1 {d : ℕ} (A : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    ((if b = c then (1:ℂ) else 0) * (if e = a then 1 else 0)) = (A*A).trace := by
  simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.trace, Matrix.mul_apply]
lemma avrV_S2 {d : ℕ} (A ρ : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    (ρ b c * (if e = a then 1 else 0)) = (A*ρ*A).trace := by
  simp [mul_ite, Finset.sum_ite_eq', Matrix.trace, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring
lemma avrV_S3 {d : ℕ} (A ρ : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    ((if b = c then 1 else 0) * ρ e a) = (A*A*ρ).trace := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Matrix.trace, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
lemma avrV_S4 {d : ℕ} (A : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    ((if b = a then 1 else 0) * (if e = c then 1 else 0)) = A.trace * A.trace := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.trace, Finset.sum_mul_sum]
lemma avrV_S5 {d : ℕ} (A ρ : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    (ρ b a * (if e = c then 1 else 0)) = A.trace * (A*ρ).trace := by
  simp [mul_ite, Finset.sum_ite_eq', Matrix.trace, Matrix.mul_apply, Finset.sum_mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring
lemma avrV_S6 {d : ℕ} (A ρ : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e *
    ((if b = a then 1 else 0) * ρ e c) = A.trace * (A*ρ).trace := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.trace, Matrix.mul_apply,
    Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma avrV_S7 {d : ℕ} (A ρ : Op d) : ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e * (ρ b a * ρ e c) =
    (A*ρ).trace ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def avrV_M2 {d : ℕ} (ρ : Op d) (a b c e : Fin d) : ℂ :=
  (1 / ((d:ℂ)+2)) * (((d:ℂ)+1) * ((if a = e then 1 else 0) * (if c = b then 1 else 0)
        + ρ a e * (if c = b then 1 else 0) + (if a = e then 1 else 0) * ρ c b)
        - ((if a = b then 1 else 0) * (if c = e then 1 else 0) + ρ a b * (if c = e then 1 else 0)
          + (if a = b then 1 else 0) * ρ c e))

def avrV_K {d : ℕ} (ρ : Op d) (a b c e : Fin d) : ℂ := avrV_M2 ρ a b c e - ρ a b * ρ c e

def avrV_q {d : ℕ} (ρ A : Op d) : ℂ := ∑ a, ∑ b, ∑ c, ∑ e, A a b * A c e * avrV_K ρ b a e c

lemma avrV_q_eq {d : ℕ} (ρ A : Op d) : avrV_q ρ A =
    (1 / ((d:ℂ)+2)) * (((d:ℂ)+1) * ((A*A).trace + (A*ρ*A).trace + (A*A*ρ).trace)
      - (A.trace * A.trace + A.trace * (A*ρ).trace + A.trace * (A*ρ).trace)) - (A*ρ).trace ^ 2 := by
  nth_rw 2 [← avrV_S6 A ρ]
  rw [← avrV_S1, ← avrV_S2, ← avrV_S3, ← avrV_S4, ← avrV_S5, ← avrV_S7]
  unfold avrV_q avrV_K avrV_M2
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma avrV_q_le {d : ℕ} (ρ : State d) {A : Op d} (hA : A.IsHermitian) :
    (avrV_q ρ.val A).re ≤ 3 * (A*A).trace.re := by
  have hρ : ρ.val.IsHermitian := ρ.2.1.isHermitian
  have hAA : (A*A).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self A
    rwa [hA.eq] at this
  have hAAh : (A*A).IsHermitian := hAA.isHermitian
  have h2 : (A*ρ.val*A).trace = (ρ.val*(A*A)).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h3 : (A*A*ρ.val).trace = (ρ.val*(A*A)).trace := Matrix.trace_mul_comm _ _
  have hle := (avrV_tr_le ρ hAA).2
  have hS0 : 0 ≤ (A*A).trace.re := (Complex.nonneg_iff.mp hAA.trace_nonneg).1
  have ht : A.trace = (A.trace.re : ℂ) := Complex.ext rfl (by simp [avrV_im_trace1 hA])
  have hp : (A*ρ.val).trace = ((A*ρ.val).trace.re : ℂ) :=
    Complex.ext rfl (by simp [avrV_im_trace hA hρ])
  have hs : (A*A).trace = ((A*A).trace.re : ℂ) := Complex.ext rfl (by simp [avrV_im_trace hA hA])
  have hr : (ρ.val*(A*A)).trace = ((ρ.val*(A*A)).trace.re : ℂ) :=
    Complex.ext rfl (by simp [avrV_im_trace hρ hAAh])
  rw [avrV_q_eq, h2, h3]
  set T := A.trace.re
  set P := (A*ρ.val).trace.re
  set S := (A*A).trace.re
  set R := (ρ.val*(A*A)).trace.re
  rw [ht, hp, hs, hr]
  have hd2 : (0:ℝ) < (d:ℝ) + 2 := by positivity
  have : (1 / ((d:ℂ)+2)) * (((d:ℂ)+1) * ((S:ℂ) + R + R) - (T * T + T * P + T * P)) - (P:ℂ) ^ 2
      = (((1 / ((d:ℝ)+2)) * (((d:ℝ)+1) * (S + R + R) - (T * T + T * P + T * P)) - P ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]
  rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ hd2]
  nlinarith [sq_nonneg (T + P), sq_nonneg P]

lemma avrV_outer_psd {d : ℕ} (u : Fin d → ℂ) : (outer u).PosSemidef := by
  have : outer u = vecMulVec u (star u) := by ext i j; simp [outer, vecMulVec]
  rw [this]; exact posSemidef_vecMulVec_self_star u

lemma avrV_shadow_herm {d : ℕ} (u : Fin d → ℂ) : (shadow u).IsHermitian := by
  unfold shadow
  refine IsHermitian.sub ?_ isHermitian_one
  have h := (avrV_outer_psd u).isHermitian
  unfold IsHermitian at h ⊢
  rw [conjTranspose_smul, h]; simp

def avrV_w {d : ℕ} (ρ : Op d) (a b : Fin d) (u : Fin d → ℂ) : ℂ := (shadow u - ρ) a b

@[fun_prop] lemma avrV_w_cont {d : ℕ} (ρ : Op d) (a b : Fin d) : Continuous (avrV_w ρ a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp (avrV_shadow_cont.sub continuous_const))



lemma avrV_m1 {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (a b : Fin d) :
    ∫ u, shadow u a b ∂(uniformLaw H ρ.val) = ρ.val a b := by
  have h := congrArg (fun M => M a b) (uniform_povm_moments hd H ρ).2.2.2.1
  simpa using h

lemma avrV_wmean {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (a b : Fin d) :
    ∫ u, avrV_w ρ.val a b u ∂(uniformLaw H ρ.val) = 0 := by
  have := (uniform_povm_moments hd H ρ).1
  unfold avrV_w
  simp only [Matrix.sub_apply]
  rw [integral_sub ((uniform_povm_moments hd H ρ).2.1 a b) (integrable_const _), avrV_m1 hd H ρ]
  simp

lemma avrV_m2 {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (a b c e : Fin d) :
    ∫ u, shadow u a b * shadow u c e ∂(uniformLaw H ρ.val) =
      (1 / ((d:ℂ)+2)) * (((d:ℂ)+1) * ((if a = e then 1 else 0) * (if c = b then 1 else 0)
        + ρ.val a e * (if c = b then 1 else 0) + (if a = e then 1 else 0) * ρ.val c b)
        - ((if a = b then 1 else 0) * (if c = e then 1 else 0) + ρ.val a b * (if c = e then 1 else 0)
          + (if a = b then 1 else 0) * ρ.val c e)) := by
  have h := congrArg (fun M => M ![a,c] ![b,e]) (uniform_povm_moments hd H ρ).2.2.2.2
  simp only [Matrix.of_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    Matrix.sub_apply] at h
  simp only [Matrix.mul_apply, permutationOp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simp only [tensorPower, tensorPair, Fin.prod_univ_two, Matrix.of_apply, Matrix.add_apply,
    Matrix.one_apply] at h
  simp [Equiv.swap_apply_def] at h
  rw [h]; clear h
  split_ifs <;> simp_all <;> ring_nf <;> simp

@[fun_prop] lemma avrV_sh_cont {d : ℕ} (a b : Fin d) : Continuous (fun u : Fin d → ℂ => shadow u a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp avrV_shadow_cont)

lemma avrV_ww {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (a b c e : Fin d) :
    ∫ u, avrV_w ρ.val a b u * avrV_w ρ.val c e u ∂(uniformLaw H ρ.val) = avrV_K ρ.val a b c e := by
  have := (uniform_povm_moments hd H ρ).1
  have hI : ∀ f : (Fin d → ℂ) → ℂ, Continuous f → Integrable f (uniformLaw H ρ.val) :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  have heq : (fun u => avrV_w ρ.val a b u * avrV_w ρ.val c e u) = fun u =>
      shadow u a b * shadow u c e - ρ.val a b * shadow u c e - ρ.val c e * shadow u a b
        + ρ.val a b * ρ.val c e := by
    funext u; simp only [avrV_w, Matrix.sub_apply]; ring
  rw [heq, integral_add (hI _ (by fun_prop)) (integrable_const _),
    integral_sub (hI _ (by fun_prop)) (hI _ (by fun_prop)),
    integral_sub (hI _ (by fun_prop)) (hI _ (by fun_prop)),
    integral_const_mul, integral_const_mul, avrV_m1 hd H ρ, avrV_m1 hd H ρ, avrV_m2 hd H ρ]
  simp only [integral_const, probReal_univ, one_smul, avrV_K, avrV_M2]
  ring

lemma avrV_sig {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    ∑ p : Fin d × Fin d, ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u ∂(uniformLaw H ρ.val)
      = (d:ℂ)^2 + d - 1 - (ρ.val * ρ.val).trace := by
  simp only [avrV_ww hd H ρ]
  have htr : ∑ a, ρ.val a a = 1 := ρ.2.2
  have hd2 : (d:ℂ) + 2 ≠ 0 := by norm_cast
  simp [avrV_K, avrV_M2, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', htr,
    Matrix.trace, Matrix.mul_apply]
  field_simp
  ring

lemma avrV_outer_sq {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    outer u * outer u = outer u := by
  ext i j
  simp only [outer, Matrix.mul_apply]
  calc ∑ k, u i * star (u k) * (u k * star (u j))
      = u i * star (u j) * ∑ k, star (u k) * u k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
    _ = u i * star (u j) := by rw [hu, mul_one]

lemma avrV_shadow_sq {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    shadow u * shadow u = ((d:ℂ) - 1) • shadow u + (d:ℂ) • (1 : Op d) := by
  unfold shadow
  have h := avrV_outer_sq u hu
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  split_ifs <;> ring

lemma avrV_trO {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    (outer u).trace = 1 := by
  rw [← hu]; simp [Matrix.trace, outer, mul_comm]

lemma avrV_trX {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    (shadow u).trace = 1 := by
  unfold shadow
  rw [trace_sub, trace_smul, avrV_trO u hu, trace_one]
  simp

lemma avrV_trXX {d : ℕ} (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    (shadow u * shadow u).trace = (d:ℂ)^2 + d - 1 := by
  rw [avrV_shadow_sq u hu, trace_add, trace_smul, trace_smul, avrV_trX u hu, trace_one]
  simp; ring

lemma avrV_trWW {d : ℕ} (ρ : Op d) (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    ((shadow u - ρ) * (shadow u - ρ)).trace =
      (d:ℂ)^2 + d - 1 - 2 * (ρ * shadow u).trace + (ρ * ρ).trace := by
  rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, avrV_trXX u hu,
    Matrix.trace_mul_comm (shadow u) ρ]
  ring

lemma avrV_g_bounds {d : ℕ} (ρ : State d) (u : Fin d → ℂ) (hu : ∑ a, star (u a) * u a = 1) :
    -1 ≤ (ρ.val * shadow u).trace.re ∧ (ρ.val * shadow u).trace.re ≤ d := by
  have h1 : (ρ.val * shadow u).trace.re = ((d:ℝ)+1) * (ρ.val * outer u).trace.re - 1 := by
    unfold shadow
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, ρ.2.2]
    simp
  have h2 := avrV_tr_le ρ (avrV_outer_psd u)
  rw [avrV_trO u hu] at h2
  simp only [Complex.one_re] at h2
  rw [h1]
  constructor <;> nlinarith [h2.1, h2.2]

lemma avrV_g_int {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    ∫ u, (ρ.val * shadow u).trace ∂(uniformLaw H ρ.val) = (ρ.val * ρ.val).trace := by
  have hI : ∀ f : (Fin d → ℂ) → ℂ, Continuous f → Integrable f (uniformLaw H ρ.val) :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [integral_finsetSum _ (fun a _ => hI _ (by fun_prop))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hI _ (by fun_prop))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, avrV_m1 hd H ρ]

def avrV_tau {d : ℕ} (ρ : Op d) (u : Fin d → ℂ) : ℂ :=
  ∑ p : Fin d × Fin d, avrV_w ρ p.1 p.2 u * avrV_w ρ p.2 p.1 u

lemma avrV_tau_eq {d : ℕ} (ρ : Op d) (u : Fin d → ℂ) :
    avrV_tau ρ u = ((shadow u - ρ) * (shadow u - ρ)).trace := by
  simp [avrV_tau, avrV_w, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]

lemma avrV_tau_im {d : ℕ} (ρ : State d) (u : Fin d → ℂ) : (avrV_tau ρ.val u).im = 0 := by
  rw [avrV_tau_eq]
  have h : (shadow u - ρ.val).IsHermitian := (avrV_shadow_herm u).sub ρ.2.1.isHermitian
  exact avrV_im_trace h h

lemma avrV_P2 {d : ℕ} (ρ : Op d) : powerSum ρ 2 = (ρ * ρ).trace.re := by
  unfold powerSum; rw [sq]

lemma avrV_F4 {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    (∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d, ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u *
      avrV_w ρ.val p'.1 p'.2 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val)).re
      - ((d:ℝ)^2 + d - 1 - powerSum ρ.val 2)^2 ≤ 4 * (d:ℝ)^2 := by
  have := (uniform_povm_moments hd H ρ).1
  set ν := uniformLaw H ρ.val with hν
  have hI : ∀ f : (Fin d → ℂ) → ℂ, Continuous f → Integrable f ν :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  have hIR : ∀ f : (Fin d → ℂ) → ℝ, Continuous f → Integrable f ν :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  have hsc := @avrV_shadow_cont d
  have hS : ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d, ∫ u, avrV_w ρ.val p.1 p.2 u *
      avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.1 p'.2 u * avrV_w ρ.val p'.2 p'.1 u ∂ν =
      ∫ u, avrV_tau ρ.val u ^ 2 ∂ν := by
    have : (fun u => avrV_tau ρ.val u ^ 2) = fun u => ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
        avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.1 p'.2 u *
          avrV_w ρ.val p'.2 p'.1 u := by
      funext u
      simp only [avrV_tau, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, integral_finsetSum _ (fun p _ => hI _ (by fun_prop))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (fun p' _ => hI _ (by fun_prop))]
  rw [hS]
  set P2 := powerSum ρ.val 2 with hP2
  set D : ℝ := (d:ℝ)^2 + d - 1 with hD
  set g : (Fin d → ℂ) → ℝ := fun u => (ρ.val * shadow u).trace.re with hg
  have hgc : Continuous g := by fun_prop
  have hre : (∫ u, avrV_tau ρ.val u ^ 2 ∂ν).re = ∫ u, (D + P2 - 2 * g u) ^ 2 ∂ν := by
    have h1 := integral_re (hI (fun u => avrV_tau ρ.val u ^ 2) (by unfold avrV_tau; fun_prop))
    simp only [RCLike.re_to_complex] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [avr_ae_unit hd H ρ] with u hu
    have hτ : (avrV_tau ρ.val u).re = D + P2 - 2 * g u := by
      rw [avrV_tau_eq, avrV_trWW ρ.val u hu, hP2, avrV_P2, hg]
      simp [hD, sq]; ring
    rw [sq, Complex.mul_re, avrV_tau_im, hτ]
    ring
  have hgint : ∫ u, g u ∂ν = P2 := by
    have h1 := integral_re (hI (fun u => (ρ.val * shadow u).trace) (by fun_prop))
    simp only [RCLike.re_to_complex] at h1
    rw [hg, h1, avrV_g_int hd H ρ, hP2, avrV_P2]
  have hg2 : ∫ u, g u ^ 2 ∂ν ≤ (d:ℝ)^2 := by
    have : ∫ u, g u ^ 2 ∂ν ≤ ∫ _u, (d:ℝ)^2 ∂ν := by
      refine integral_mono_ae (hIR _ (by fun_prop)) (integrable_const _) ?_
      filter_upwards [avr_ae_unit hd H ρ] with u hu
      obtain ⟨h1, h2⟩ := avrV_g_bounds ρ u hu
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
      simp only [hg]
      nlinarith
    simpa using this
  have hexp : (fun u => (D + P2 - 2 * g u) ^ 2) =
      fun u => ((D + P2) ^ 2 - (4 * (D + P2)) * g u) + 4 * g u ^ 2 := by
    funext u; ring
  rw [hre, hexp, integral_add (by exact (integrable_const _).sub ((hIR _ hgc).const_mul _))
      ((hIR _ (by fun_prop)).const_mul _),
    integral_sub (integrable_const _) ((hIR _ hgc).const_mul _), integral_const_mul,
    integral_const_mul, hgint]
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg P2]

lemma avrV_sigre {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    ∑ p : Fin d × Fin d, ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u ∂(uniformLaw H ρ.val)
      = (((d:ℝ)^2 + d - 1 - powerSum ρ.val 2 : ℝ) : ℂ) := by
  rw [avrV_sig hd H ρ, avrV_P2]
  apply Complex.ext
  · simp [sq]
  · simp [sq, avrV_im_trace ρ.2.1.isHermitian ρ.2.1.isHermitian]

lemma avrV_Cb {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    (∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
      (∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p'.1 p'.2 u ∂(uniformLaw H ρ.val)) *
      (∫ u, avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val))).re
      ≤ 3 * ((d:ℝ)^2 + d - 1 - powerSum ρ.val 2) := by
  have := (uniform_povm_moments hd H ρ).1
  set ν := uniformLaw H ρ.val with hν
  have hI : ∀ f : (Fin d → ℂ) → ℂ, Continuous f → Integrable f ν :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  have hIR : ∀ f : (Fin d → ℂ) → ℝ, Continuous f → Integrable f ν :=
    fun f hf => avr_cont_integrable_one hd H ρ f hf
  have h1 : ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
      (∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p'.1 p'.2 u ∂ν) *
      (∫ u, avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.2 p'.1 u ∂ν) =
      ∫ u, avrV_q ρ.val (shadow u - ρ.val) ∂ν := by
    have hq : (fun u => avrV_q ρ.val (shadow u - ρ.val)) = fun u =>
        ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d, avrV_w ρ.val p.1 p.2 u *
          avrV_w ρ.val p'.1 p'.2 u * avrV_K ρ.val p.2 p.1 p'.2 p'.1 := by
      funext u
      simp only [avrV_q, Fintype.sum_prod_type]
      rfl
    rw [hq, integral_finsetSum _ (fun p _ => hI _ (by fun_prop))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (fun p' _ => hI _ (by fun_prop))]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [avrV_ww hd H ρ p.2 p.1 p'.2 p'.1, integral_mul_const]
  rw [h1]
  have h2 := integral_re (hI (fun u => avrV_q ρ.val (shadow u - ρ.val))
    (by unfold avrV_q avrV_K; fun_prop))
  simp only [RCLike.re_to_complex] at h2
  rw [← h2]
  have h3 : ∫ u, (avrV_q ρ.val (shadow u - ρ.val)).re ∂ν ≤ ∫ u, 3 * (avrV_tau ρ.val u).re ∂ν := by
    refine integral_mono (hIR _ ?_) (hIR _ ?_) fun u => ?_
    · unfold avrV_q avrV_K; fun_prop
    · unfold avrV_tau; fun_prop
    · rw [avrV_tau_eq]
      exact avrV_q_le ρ ((avrV_shadow_herm u).sub ρ.2.1.isHermitian)
  refine h3.trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  have h4 := integral_re (hI (fun u => avrV_tau ρ.val u) (by unfold avrV_tau; fun_prop))
  simp only [RCLike.re_to_complex] at h4
  rw [h4]
  unfold avrV_tau
  rw [integral_finsetSum _ (fun p _ => hI _ (by fun_prop)), avrV_sigre hd H ρ, Complex.ofReal_re]

/-! ## Assembly -/

lemma avrV_prelim_herm {d n : ℕ} (v : Fin n → Fin d → ℂ) : (prelim v).IsHermitian := by
  unfold prelim
  ext i j
  have h : ∀ k, (shadow (v k))ᴴ = shadow (v k) := fun k => avrV_shadow_herm (v k)
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [star_smul, star_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have := congrFun (congrFun (h k) i) j
  simpa [Matrix.conjTranspose_apply] using this

def avrV_T {d n : ℕ} (ρ : Op d) (v : Fin n → Fin d → ℂ) : ℂ :=
  ((prelim v - ρ) * (prelim v - ρ)).trace

lemma avrV_T_im {d n : ℕ} (ρ : State d) (v : Fin n → Fin d → ℂ) : (avrV_T ρ.val v).im = 0 := by
  have h : (prelim v - ρ.val).IsHermitian := (avrV_prelim_herm v).sub ρ.2.1.isHermitian
  exact avrV_im_trace h h

lemma avrV_entry {d n : ℕ} (hn : 1 ≤ n) (ρ : Op d) (v : Fin n → Fin d → ℂ) (a b : Fin d) :
    (prelim v - ρ) a b = (1 / (n:ℂ)) * ∑ i, avrV_w ρ a b (v i) := by
  have hn0 : (n:ℂ) ≠ 0 := by norm_cast; omega
  simp only [avrV_w, prelim, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.real_smul]
  push_cast
  field_simp

lemma avrV_T_expand {d n : ℕ} (hn : 1 ≤ n) (ρ : Op d) (v : Fin n → Fin d → ℂ) :
    avrV_T ρ v = (1 / (n:ℂ))^2 * ∑ p : Fin d × Fin d, ∑ q : Fin n × Fin n,
      avrV_w ρ p.1 p.2 (v q.1) * avrV_w ρ p.2 p.1 (v q.2) := by
  unfold avrV_T
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, avrV_entry hn, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, sq]

lemma avr_EN {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (H : HaarBasis d) (ρ : State d) :
    ∫ v, avrN ρ.val v ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val) =
      (((d:ℝ)^2 + d - 1) - powerSum ρ.val 2) / n := by
  have := (uniform_povm_moments hd H ρ).1
  set ν := uniformLaw H ρ.val with hν
  set μ := Measure.pi fun _ : Fin n => ν with hμ
  have hIp : ∀ f : (Fin n → Fin d → ℂ) → ℂ, Continuous f → Integrable f μ :=
    fun f hf => avr_cont_integrable_pi (F := ℂ) hd H ρ f hf
  have hn0 : (n:ℂ) ≠ 0 := by norm_cast; omega
  have hTc : Continuous (fun v : Fin n → Fin d → ℂ => avrV_T ρ.val v) := by
    have : (fun v : Fin n → Fin d → ℂ => avrV_T ρ.val v) = fun v => (1 / (n:ℂ))^2 *
        ∑ p : Fin d × Fin d, ∑ q : Fin n × Fin n,
          avrV_w ρ.val p.1 p.2 (v q.1) * avrV_w ρ.val p.2 p.1 (v q.2) := by
      funext v; exact avrV_T_expand hn ρ.val v
    rw [this]; fun_prop
  have h1 := integral_re (hIp _ hTc)
  simp only [RCLike.re_to_complex] at h1
  show ∫ v, (avrV_T ρ.val v).re ∂μ = _
  rw [h1]
  simp only [avrV_T_expand hn]
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => hIp _ (by fun_prop))]
  have h2 : ∀ p : Fin d × Fin d, ∫ v, ∑ q : Fin n × Fin n,
      avrV_w ρ.val p.1 p.2 (v q.1) * avrV_w ρ.val p.2 p.1 (v q.2) ∂μ =
      (n:ℂ) * ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u ∂ν := by
    intro p
    rw [integral_finsetSum _ (fun q _ => hIp _ (by fun_prop))]
    simp only [hμ, avrV_slot2 ν (avrV_w ρ.val p.1 p.2) (avrV_w ρ.val p.2 p.1)
      (avrV_wmean hd H ρ p.1 p.2)]
    exact avrV_sum2 _
  simp only [h2]
  rw [← Finset.mul_sum, avrV_sigre hd H ρ]
  rw [show (1 / (n:ℂ))^2 * ((n:ℂ) * (((d:ℝ)^2 + d - 1 - powerSum ρ.val 2 : ℝ) : ℂ)) =
      (((((d:ℝ)^2 + d - 1) - powerSum ρ.val 2) / n : ℝ) : ℂ) by push_cast; field_simp]
  exact Complex.ofReal_re _

lemma avrV_EN2 {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (H : HaarBasis d) (ρ : State d) :
    ∫ v, avrN ρ.val v ^ 2 ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val) =
      ((1 / (n:ℂ))^4 * ((n:ℂ) * (∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
        ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u *
          avrV_w ρ.val p'.1 p'.2 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val))
        + ((n:ℂ)^2 - n) * ((∑ p : Fin d × Fin d,
            ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u ∂(uniformLaw H ρ.val))^2
          + 2 * ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
            (∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p'.1 p'.2 u ∂(uniformLaw H ρ.val)) *
            (∫ u, avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val))))).re := by
  have := (uniform_povm_moments hd H ρ).1
  set ν := uniformLaw H ρ.val with hν
  set μ := Measure.pi fun _ : Fin n => ν with hμ
  have hIp : ∀ f : (Fin n → Fin d → ℂ) → ℂ, Continuous f → Integrable f μ :=
    fun f hf => avr_cont_integrable_pi (F := ℂ) hd H ρ f hf
  set w := avrV_w ρ.val with hw
  have hT2 : (fun v : Fin n → Fin d → ℂ => avrV_T ρ.val v ^ 2) = fun v => (1 / (n:ℂ))^4 *
      ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d, ∑ q : Fin n × Fin n, ∑ q' : Fin n × Fin n,
        w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) := by
    funext v
    rw [avrV_T_expand hn, mul_pow, ← pow_mul, sq (∑ p : Fin d × Fin d, _), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    ring
  have hT2c : Continuous (fun v : Fin n → Fin d → ℂ => avrV_T ρ.val v ^ 2) := by
    rw [hT2]; fun_prop
  have h1 := integral_re (hIp _ hT2c)
  simp only [RCLike.re_to_complex] at h1
  have h0 : ∀ v : Fin n → Fin d → ℂ, avrN ρ.val v ^ 2 = (avrV_T ρ.val v ^ 2).re := by
    intro v
    show (avrV_T ρ.val v).re ^ 2 = _
    rw [sq, sq, Complex.mul_re, avrV_T_im]; ring
  simp only [h0]
  rw [h1, hT2, integral_const_mul]
  congr 2
  rw [integral_finsetSum _ (fun p _ => hIp _ (by fun_prop))]
  have hslot : ∀ p p' : Fin d × Fin d, ∫ v, ∑ q : Fin n × Fin n, ∑ q' : Fin n × Fin n,
      w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) ∂μ =
      (n:ℂ) * ((∫ u, w p.1 p.2 u * w p.2 p.1 u * w p'.1 p'.2 u * w p'.2 p'.1 u ∂ν)
          - (∫ u, w p.1 p.2 u * w p.2 p.1 u ∂ν) * (∫ u, w p'.1 p'.2 u * w p'.2 p'.1 u ∂ν)
          - (∫ u, w p.1 p.2 u * w p'.1 p'.2 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.2 p'.1 u ∂ν)
          - (∫ u, w p.1 p.2 u * w p'.2 p'.1 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.1 p'.2 u ∂ν))
      + (n:ℂ)^2 * ((∫ u, w p.1 p.2 u * w p.2 p.1 u ∂ν) * (∫ u, w p'.1 p'.2 u * w p'.2 p'.1 u ∂ν)
          + (∫ u, w p.1 p.2 u * w p'.1 p'.2 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.2 p'.1 u ∂ν)
          + (∫ u, w p.1 p.2 u * w p'.2 p'.1 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.1 p'.2 u ∂ν)) := by
    intro p p'
    rw [integral_finsetSum _ (fun q _ => hIp _ (by fun_prop))]
    have hq : ∀ q : Fin n × Fin n, ∫ v, ∑ q' : Fin n × Fin n,
        w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) ∂μ =
        ∑ q' : Fin n × Fin n, ∫ v,
        w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) ∂μ :=
      fun q => integral_finsetSum _ (fun q' _ => hIp _ (by fun_prop))
    simp only [hq]
    simp only [hμ, avrV_slot4 ν (w p.1 p.2) (w p.2 p.1) (w p'.1 p'.2) (w p'.2 p'.1)
      (avrV_wmean hd H ρ _ _) (avrV_wmean hd H ρ _ _) (avrV_wmean hd H ρ _ _)
      (avrV_wmean hd H ρ _ _)]
    exact avrV_sum4 _ _ _ _
  have hinner : ∀ p : Fin d × Fin d, ∫ v, ∑ p' : Fin d × Fin d, ∑ q : Fin n × Fin n,
      ∑ q' : Fin n × Fin n,
      w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) ∂μ =
      ∑ p' : Fin d × Fin d, ∫ v, ∑ q : Fin n × Fin n, ∑ q' : Fin n × Fin n,
      w p.1 p.2 (v q.1) * w p.2 p.1 (v q.2) * w p'.1 p'.2 (v q'.1) * w p'.2 p'.1 (v q'.2) ∂μ :=
    fun p => integral_finsetSum _ (fun p' _ => hIp _ (by fun_prop))
  simp only [hinner, hslot]
  have hC' : ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
      (∫ u, w p.1 p.2 u * w p'.2 p'.1 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.1 p'.2 u ∂ν) =
      ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
      (∫ u, w p.1 p.2 u * w p'.1 p'.2 u ∂ν) * (∫ u, w p.2 p.1 u * w p'.2 p'.1 u ∂ν) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d)) (fun p'' : Fin d × Fin d =>
      (∫ u, w p.1 p.2 u * w p''.1 p''.2 u ∂ν) * (∫ u, w p.2 p.1 u * w p''.2 p''.1 u ∂ν))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hC', ← Finset.sum_mul]
  ring

lemma avr_VarN {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (H : HaarBasis d) (ρ : State d) :
    ∫ v, avrN ρ.val v ^ 2 ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val) -
      (∫ v, avrN ρ.val v ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val)) ^ 2 ≤
      24 * (d:ℝ)^2 / (n:ℝ)^2 := by
  rw [avrV_EN2 hd hn H ρ, avr_EN hd hn H ρ, avrV_sigre hd H ρ]
  have hF := avrV_F4 hd H ρ
  have hC := avrV_Cb hd H ρ
  set F4 := ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
        ∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p.2 p.1 u *
          avrV_w ρ.val p'.1 p'.2 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val)
  set C := ∑ p : Fin d × Fin d, ∑ p' : Fin d × Fin d,
            (∫ u, avrV_w ρ.val p.1 p.2 u * avrV_w ρ.val p'.1 p'.2 u ∂(uniformLaw H ρ.val)) *
            (∫ u, avrV_w ρ.val p.2 p.1 u * avrV_w ρ.val p'.2 p'.1 u ∂(uniformLaw H ρ.val))
  set σ : ℝ := (d:ℝ)^2 + d - 1 - powerSum ρ.val 2 with hσ
  have hP0 : 0 ≤ powerSum ρ.val 2 := by
    rw [avrV_P2]; exact (avrV_tr_le ρ ρ.2.1).1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hσle : σ ≤ 2 * (d:ℝ)^2 := by rw [hσ]; nlinarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hre : ((1 / (n:ℂ))^4 * ((n:ℂ) * F4 + ((n:ℂ)^2 - n) * ((σ:ℂ)^2 + 2 * C))).re =
      (1 / (n:ℝ)^3) * F4.re + (((n:ℝ)^2 - n) / (n:ℝ)^4) * (σ^2 + 2 * C.re) := by
    have : (1 / (n:ℂ))^4 * ((n:ℂ) * F4 + ((n:ℂ)^2 - n) * ((σ:ℂ)^2 + 2 * C)) =
        ((1 / (n:ℝ)^3 : ℝ) : ℂ) * F4 + ((((n:ℝ)^2 - n) / (n:ℝ)^4 : ℝ) : ℂ) *
          (((σ^2 : ℝ) : ℂ) + 2 * C) := by
      have hn0 : (n:ℂ) ≠ 0 := by norm_cast; omega
      push_cast; field_simp
    rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re,
      Complex.ofReal_re]
    simp
  rw [hre]
  have key : F4.re - σ^2 + 2 * ((n:ℝ) - 1) * C.re ≤ 24 * (d:ℝ)^2 * n := by
    have h1 : ((n:ℝ) - 1) * C.re ≤ ((n:ℝ) - 1) * (6 * (d:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hexp : (1 / (n:ℝ)^3) * F4.re + (((n:ℝ)^2 - n) / (n:ℝ)^4) * (σ^2 + 2 * C.re) - (σ / n)^2
      = (F4.re - σ^2 + 2 * ((n:ℝ) - 1) * C.re) / (n:ℝ)^3 := by
    field_simp; ring
  rw [hexp, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (24 * (d:ℝ)^2 * n) * (n:ℝ)^2 = 24 * (d:ℝ)^2 * (n:ℝ)^3 := by ring
  nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]

/-! ## Assembly -/

theorem solution {d n m : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (hm : 1 ≤ m) (H : HaarBasis d) (ρ : State d) :
  IsProbabilityMeasure (adaptiveLaw H ρ.val n m) ∧
  MemLp (adaptiveEstimate (d:=d) (n:=n) (m:=m)) 2 (adaptiveLaw H ρ.val n m) ∧
  (∫ a, adaptiveEstimate a ∂adaptiveLaw H ρ.val n m) = powerSum ρ.val 2 ∧
  variance (adaptiveEstimate (d:=d) (n:=n) (m:=m)) (adaptiveLaw H ρ.val n m) ≤
    24*(d : ℝ)^2/(n : ℝ)^2 + 4*powerSum ρ.val 3/(m : ℝ) + 8*(d : ℝ)/((m : ℝ)*n) := by
  classical
  obtain ⟨hν, -⟩ := uniform_povm_moments hd H ρ
  set ν := uniformLaw H ρ.val with hνdef
  set μ₁ := Measure.pi fun _ : Fin n => ν with hμ₁
  -- the second-stage kernel
  let κ₀ : Kernel (Fin n → Fin d → ℂ) (Fin m → ℝ) :=
    ⟨fun v => Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v)),
      (avr_obs_kernel_meas ρ m).comp avr_prelim_cont.measurable⟩
  have : IsMarkovKernel κ₀ := ⟨fun v => by
    show IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let κ := Kernel.deterministic (id : (Fin n → Fin d → ℂ) → _) measurable_id ×ₖ κ₀
  have hκ : ∀ v, κ v = (Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))).map
      (fun y => (v, y)) := by
    intro v
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply, id]
    rw [Measure.dirac_prod]; rfl
  have hlaw : adaptiveLaw H ρ.val n m = κ ∘ₘ μ₁ := by
    unfold adaptiveLaw
    congr 1
    funext v; exact (hκ v).symm
  have hint : ∀ (f : (Fin n → Fin d → ℂ) × (Fin m → ℝ) → ℝ) v, Measurable f →
      ∫ a, f a ∂κ v = ∫ y, f (v, y) ∂(Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))) := by
    intro f v hf
    rw [hκ v, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hpc : Continuous (fun v : Fin n → Fin d → ℂ => prelim v) := avr_prelim_cont
  have hZmeas : Measurable (adaptiveEstimate (d:=d) (n:=n) (m:=m)) := by
    have : Continuous (adaptiveEstimate (d:=d) (n:=n) (m:=m)) := by
      unfold adaptiveEstimate powerSum
      have h1 : Continuous fun a : (Fin n → Fin d → ℂ) × (Fin m → ℝ) => prelim a.1 :=
        hpc.comp continuous_fst
      fun_prop
    exact this.measurable
  have hNc : Continuous (fun v : Fin n → Fin d → ℂ => avrN ρ.val v) := by unfold avrN; fun_prop
  have hAc : Continuous (fun v : Fin n → Fin d → ℂ => avrA ρ.val v) := by unfold avrA; fun_prop
  have hBc : Continuous (fun v : Fin n → Fin d → ℂ => avrB ρ.val v) := by unfold avrB; fun_prop
  have hPc : Continuous (fun v => avrP (d:=d) (n:=n) v) := by unfold avrP powerSum; fun_prop
  set D : ℝ := (d:ℝ)^2 + d - 1 with hD
  set c : ℝ := 1 + 1/(n:ℝ) with hc
  set P2 := powerSum ρ.val 2 with hP2
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hcpos : 0 < c := by positivity
  have hc1 : 1 ≤ c := by
    have : 0 ≤ 1/(n:ℝ) := by positivity
    linarith
  let G : (Fin n → Fin d → ℂ) → ℝ := fun v =>
    ((2 * avrA ρ.val v - avrP v + D/n)^2 + 4*(avrB ρ.val v - avrA ρ.val v^2)/m)/c^2
  have hGc : Continuous G := by fun_prop
  have hint' : ∀ (f : (Fin n → Fin d → ℂ) × (Fin m → ℝ) → ℝ), Integrable f (κ ∘ₘ μ₁) →
      ∫ a, f a ∂(κ ∘ₘ μ₁) = ∫ v, ∫ a, f a ∂κ v ∂μ₁ := by
    intro f hf
    rw [Measure.comp_eq_comp_const_apply] at hf ⊢
    rw [ProbabilityTheory.Kernel.integral_comp hf]
    simp
  have hZ2int : Integrable (fun a => adaptiveEstimate a ^ 2) (κ ∘ₘ μ₁) := by
    rw [Measure.integrable_comp_iff (hZmeas.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun v => ?_), ?_⟩
    · rw [hκ v, integrable_map_measure (hZmeas.pow_const 2).aestronglyMeasurable (by fun_prop)]
      exact (avr_inner ρ hm v).2.1
    · have : (fun v => ∫ a, ‖adaptiveEstimate a ^ 2‖ ∂κ v) = G := by
        funext v
        rw [hint _ v ((hZmeas.pow_const 2).norm)]
        simp only [Real.norm_eq_abs, abs_pow, sq_abs]
        exact (avr_inner ρ hm v).2.2.2
      rw [this]; exact avr_cont_integrable hd H ρ G hGc
  have hprob : IsProbabilityMeasure (adaptiveLaw H ρ.val n m) := by
    rw [hlaw]; infer_instance
  have hmem : MemLp (adaptiveEstimate (d:=d) (n:=n) (m:=m)) 2 (adaptiveLaw H ρ.val n m) :=
    (memLp_two_iff_integrable_sq hZmeas.aestronglyMeasurable).2 (hlaw ▸ hZ2int)
  have hZint : Integrable (adaptiveEstimate (d:=d) (n:=n) (m:=m)) (κ ∘ₘ μ₁) := by
    rw [← hlaw]; exact hmem.integrable one_le_two
  have hNint := avr_cont_integrable hd H ρ _ hNc
  have hN2int := avr_cont_integrable hd H ρ _ (hNc.pow 2)
  have hBint := avr_cont_integrable hd H ρ _ hBc
  have hA2int := avr_cont_integrable hd H ρ _ (hAc.pow 2)
  have hEN := avr_EN hd hn H ρ
  have hEZ : ∫ a, adaptiveEstimate a ∂adaptiveLaw H ρ.val n m = P2 := by
    rw [hlaw, hint' _ hZint]
    have : (fun v => ∫ a, adaptiveEstimate a ∂κ v) =
        fun v => (P2 + D/n)/c - (1/c) * avrN ρ.val v := by
      funext v
      rw [hint _ v hZmeas, (avr_inner ρ hm v).2.2.1, avr_alg]
      ring
    rw [this, integral_sub (integrable_const _) (hNint.const_mul _), integral_const_mul, hEN]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hD, hc, hP2]
    field_simp
    ring
  have hV0 := variance_nonneg (adaptiveEstimate (d:=d) (n:=n) (m:=m)) (adaptiveLaw H ρ.val n m)
  refine ⟨hprob, hmem, hEZ, ?_⟩
  rw [variance_eq_sub hmem, hEZ] at hV0 ⊢
  have hEZ2 : ∫ a, (adaptiveEstimate ^ 2) a ∂adaptiveLaw H ρ.val n m = ∫ v, G v ∂μ₁ := by
    simp only [Pi.pow_apply]
    rw [hlaw, hint' _ hZ2int]
    congr 1; funext v
    rw [hint _ v (hZmeas.pow_const 2)]; exact (avr_inner ρ hm v).2.2.2
  set K := P2 + D/n with hK
  have hG : (fun v => G v) = fun v => (K^2/c^2 + (-2*K/c^2) * avrN ρ.val v + (1/c^2) * avrN ρ.val v ^ 2
      + (4/m/c^2) * avrB ρ.val v) - (4/m/c^2) * avrA ρ.val v ^2 := by
    funext v; simp only [G]; rw [avr_alg]; ring
  have hNint' : Integrable (fun v : Fin n → Fin d → ℂ => avrN ρ.val v ^ 2) μ₁ := hN2int
  have hA2int' : Integrable (fun v : Fin n → Fin d → ℂ => avrA ρ.val v ^ 2) μ₁ := hA2int
  have hIG : ∫ v, G v ∂μ₁ = K^2/c^2 + (-2*K/c^2) * (∫ v, avrN ρ.val v ∂μ₁)
      + (1/c^2) * (∫ v, avrN ρ.val v ^ 2 ∂μ₁) + (4/m/c^2) * (∫ v, avrB ρ.val v ∂μ₁)
      - (4/m/c^2) * (∫ v, avrA ρ.val v ^ 2 ∂μ₁) := by
    rw [show (∫ v, G v ∂μ₁) = ∫ v, (fun v => G v) v ∂μ₁ from rfl, hG]
    rw [integral_sub _ (hA2int'.const_mul _), integral_add _ (hBint.const_mul _),
      integral_add _ (hNint'.const_mul _), integral_add (integrable_const _) (hNint.const_mul _)]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      rfl
    all_goals exact avr_cont_integrable hd H ρ _ (by fun_prop)
  have hvarN := avr_VarN hd hn H ρ
  have hEB := avr_EB hd hn H ρ
  have hEA2 : 0 ≤ ∫ v, avrA ρ.val v ^ 2 ∂μ₁ := integral_nonneg (fun v => sq_nonneg _)
  rw [hEZ2, hIG] at hV0 ⊢
  set EN := ∫ v, avrN ρ.val v ∂μ₁ with hENdef
  set EN2 := ∫ v, avrN ρ.val v ^ 2 ∂μ₁
  set EB := ∫ v, avrB ρ.val v ∂μ₁
  set EA2 := ∫ v, avrA ρ.val v ^ 2 ∂μ₁
  set V := K ^ 2 / c ^ 2 + -2 * K / c ^ 2 * EN + 1 / c ^ 2 * EN2 + 4 / ↑m / c ^ 2 * EB -
      4 / ↑m / c ^ 2 * EA2 - P2 ^ 2 with hVdef
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hVX : V * c^2 = (EN2 - EN^2) + 4 * (EB - EA2) / m := by
    have hEN' : EN = (D - P2)/n := hEN
    have hcK : K - EN = c * P2 := by
      rw [hEN', hK, hc]; field_simp; ring
    rw [hVdef]; field_simp
    have : K = c * P2 + EN := by linarith
    rw [this]; ring
  have hc2 : 1 ≤ c^2 := by nlinarith
  calc V ≤ V * c^2 := le_mul_of_one_le_right hV0 hc2
    _ = (EN2 - EN^2) + 4 * (EB - EA2) / m := hVX
    _ ≤ 24*(d : ℝ)^2/(n : ℝ)^2 + 4 * (powerSum ρ.val 3 + 2 * (d:ℝ)/n) / m := by
        gcongr
        linarith
    _ = 24*(d : ℝ)^2/(n : ℝ)^2 + 4*powerSum ρ.val 3/(m : ℝ) + 8*(d : ℝ)/((m : ℝ)*n) := by
        field_simp; ring
