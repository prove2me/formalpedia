-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_logLikelihood_coord
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:29.174384+00:00
-- url     : https://prove2.me/submissions/a7dd9bc0-8215-44dd-8034-84e1deac0889

import Definitions.hex_50.hex_7d.Def_ParallelDiffusionLB_NearIsotropic_Codebook

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

theorem F3_gd_pos {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (v : E d) : 0 < gaussianDensity d τ v := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * τ := mul_pos (Real.sqrt_pos.2 (by positivity)) hτ
  positivity

theorem F3_gd_continuous (d : ℕ) (τ : ℝ) : Continuous (gaussianDensity d τ) := by
  unfold gaussianDensity; fun_prop

theorem F3_integral_uniformFinset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (f : α → ℝ) :
    ∫ y, f y ∂(uniformFinset s) = (s.card : ℝ)⁻¹ * ∑ y ∈ s, f y := by
  unfold uniformFinset
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv]
  · intro i _
    exact integrable_dirac (by simp)

theorem F3_vertex_measurable {m : ℕ} : Measurable (vertex (m := m)) := measurable_of_countable _

theorem F3_smoothDensity_codePrior {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) (x : E m) :
    smoothDensity (codePrior S) τ x = (S.card : ℝ)⁻¹ * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) := by
  unfold smoothDensity codePrior
  rw [integral_map F3_vertex_measurable.aemeasurable (f := fun y => gaussianDensity m τ (x - y))
    ((F3_gd_continuous m τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  exact F3_integral_uniformFinset S _

def F3_sg (b : Bool) : ℝ := if b then 1 else -1

theorem F3_sg_sq (b : Bool) : F3_sg b ^ 2 = 1 := by cases b <;> simp [F3_sg]

theorem F3_vertex_apply {m : ℕ} (y : Cube m) (i : Fin m) : vertex y i = F3_sg (y i) := by
  simp [vertex, F3_sg]

theorem F3_gd_prod {m : ℕ} (τ : ℝ) (v : E m) :
    gaussianDensity m τ v = (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) *
      ∏ i, Real.exp (-(v i) ^ 2 / (2 * τ ^ 2)) := by
  unfold gaussianDensity
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp

theorem F3_card_cube (m : ℕ) : ((Finset.univ : Finset (Cube m)).card : ℝ) = 2 ^ m := by
  simp

theorem F3_smoothDensity_cube {m : ℕ} (τ : ℝ) (x : E m) :
    smoothDensity (cubePrior m) τ x = (2 ^ m : ℝ)⁻¹ * ∑ y : Cube m, gaussianDensity m τ (x - vertex y) := by
  rw [show cubePrior m = codePrior (Finset.univ : Finset (Cube m)) from rfl,
    F3_smoothDensity_codePrior, F3_card_cube]

theorem F3_sum_likelihood {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    ∑ y : Cube m, likelihood τ y x = 2 ^ m := by
  unfold likelihood
  rw [← Finset.sum_div, F3_smoothDensity_cube]
  have : 0 < ∑ y : Cube m, gaussianDensity m τ (x - vertex y) :=
    Finset.sum_pos (fun i _ => F3_gd_pos hτ _) Finset.univ_nonempty
  field_simp

/-- one-coordinate factor -/
theorem F3_coord_factor {τ : ℝ} (hτ : 0 < τ) (u : ℝ) (b : Bool) :
    2 * Real.exp (-(u - F3_sg b) ^ 2 / (2 * τ ^ 2)) /
      (Real.exp (-(u - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(u + 1) ^ 2 / (2 * τ ^ 2))) =
    2 / (1 + Real.exp (-(2 * u * F3_sg b) / τ ^ 2)) := by
  have hden : Real.exp (-(u - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(u + 1) ^ 2 / (2 * τ ^ 2)) =
      Real.exp (-(u - F3_sg b) ^ 2 / (2 * τ ^ 2)) * (1 + Real.exp (-(2 * u * F3_sg b) / τ ^ 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    have hτ2 : τ ^ 2 ≠ 0 := by positivity
    cases b
    · simp only [F3_sg, Bool.false_eq_true, if_false]
      rw [add_comm]; congr 2 <;> field_simp <;> ring
    · simp only [F3_sg, if_true]
      congr 2; field_simp; ring
  rw [hden]
  have := Real.exp_pos (-(u - F3_sg b) ^ 2 / (2 * τ ^ 2))
  have : 0 < 1 + Real.exp (-(2 * u * F3_sg b) / τ ^ 2) := by positivity
  field_simp

theorem F3_likelihood_prod {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (x : E m) :
    likelihood τ y x = ∏ i, 2 / (1 + Real.exp (-(2 * x i * F3_sg (y i)) / τ ^ 2)) := by
  unfold likelihood
  rw [F3_smoothDensity_cube]
  simp_rw [F3_gd_prod]
  rw [← Finset.mul_sum]
  have hsum : ∑ y' : Cube m, ∏ i, Real.exp (-((x - vertex y') i) ^ 2 / (2 * τ ^ 2)) =
      ∏ i, (Real.exp (-(x i - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(x i + 1) ^ 2 / (2 * τ ^ 2))) := by
    have hb : ∀ i, Real.exp (-(x i - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(x i + 1) ^ 2 / (2 * τ ^ 2)) =
        ∑ b : Bool, Real.exp (-(x i - F3_sg b) ^ 2 / (2 * τ ^ 2)) := by
      intro i; simp [F3_sg, Fintype.sum_bool, add_comm, sub_neg_eq_add]
    simp_rw [hb]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro y' _
    apply Finset.prod_congr rfl; intro i _
    simp only [PiLp.sub_apply, F3_vertex_apply]
  rw [hsum]
  have hfac : ∀ i, 2 / (1 + Real.exp (-(2 * x i * F3_sg (y i)) / τ ^ 2)) =
      2 * Real.exp (-((x - vertex y) i) ^ 2 / (2 * τ ^ 2)) /
        (Real.exp (-(x i - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(x i + 1) ^ 2 / (2 * τ ^ 2))) := by
    intro i
    rw [PiLp.sub_apply, F3_vertex_apply, F3_coord_factor hτ]
  simp_rw [hfac]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hK : 0 < (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := by
    have : 0 < Real.sqrt (2 * Real.pi) * τ := mul_pos (Real.sqrt_pos.2 (by positivity)) hτ
    positivity
  have hP : 0 < ∏ i, (Real.exp (-(x i - 1) ^ 2 / (2 * τ ^ 2)) + Real.exp (-(x i + 1) ^ 2 / (2 * τ ^ 2))) :=
    Finset.prod_pos (fun i _ => by positivity)
  field_simp

theorem F3_loglik_sum {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (x : E m) :
    0 < likelihood τ y x ∧
    logLikelihood τ y x = ∑ i, (Real.log 2 -
        Real.log (1 + Real.exp (-(2 * x i * (if y i then 1 else -1)) / τ ^ 2))) := by
  have hpos : ∀ i, 0 < 2 / (1 + Real.exp (-(2 * x i * F3_sg (y i)) / τ ^ 2)) := fun i => by positivity
  refine ⟨by rw [F3_likelihood_prod hτ]; exact Finset.prod_pos (fun i _ => hpos i), ?_⟩
  unfold logLikelihood
  rw [F3_likelihood_prod hτ, Real.log_prod (fun i _ => (hpos i).ne')]
  apply Finset.sum_congr rfl; intro i _
  rw [Real.log_div (by norm_num) (by positivity)]
  rfl

def F3_G (τ w : ℝ) : ℝ := Real.log 2 - Real.log (1 + Real.exp (-(2 * (1 + τ * w)) / τ ^ 2))

theorem F3_softplus_bounds (a : ℝ) :
    0 ≤ Real.log (1 + Real.exp a) ∧ Real.log (1 + Real.exp a) ≤ Real.log 2 + |a| := by
  constructor
  · apply Real.log_nonneg; have := Real.exp_pos a; linarith
  · have h1 : 1 + Real.exp a ≤ 2 * Real.exp |a| := by
      have := Real.one_le_exp (abs_nonneg a)
      have := Real.exp_le_exp.2 (le_abs_self a)
      linarith
    calc Real.log (1 + Real.exp a) ≤ Real.log (2 * Real.exp |a|) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log 2 + |a| := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]

theorem F3_G_continuous (τ : ℝ) : Continuous (F3_G τ) := by
  unfold F3_G
  refine continuous_const.sub (Continuous.log (by fun_prop) (fun w => by positivity))

theorem F3_G_bound {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    |F3_G τ w| ≤ 2 * Real.log 2 + 2 / τ ^ 2 + 2 / τ * |w| := by
  unfold F3_G
  obtain ⟨h0, h1⟩ := F3_softplus_bounds (-(2 * (1 + τ * w)) / τ ^ 2)
  have ha : |-(2 * (1 + τ * w)) / τ ^ 2| ≤ 2 / τ ^ 2 + 2 / τ * |w| := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < τ ^ 2)]
    have : |2 * (1 + τ * w)| ≤ 2 + 2 * τ * |w| := by
      rw [abs_mul, abs_two]
      have := abs_add_le 1 (τ * w)
      rw [abs_one, abs_mul, abs_of_pos hτ] at this
      linarith
    calc |2 * (1 + τ * w)| / τ ^ 2 ≤ (2 + 2 * τ * |w|) / τ ^ 2 := by gcongr
      _ = 2 / τ ^ 2 + 2 / τ * |w| := by field_simp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_le]; constructor <;> linarith

theorem F3_G_integrable {τ : ℝ} (hτ : 0 < τ) : Integrable (F3_G τ) (gaussianReal 0 1) := by
  have hid : Integrable (fun w : ℝ => w) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    exact this
  refine Integrable.mono' ((integrable_const (2 * Real.log 2 + 2 / τ ^ 2)).add
    (hid.abs.const_mul (2 / τ))) (F3_G_continuous τ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun w => by
    rw [Real.norm_eq_abs]; exact F3_G_bound hτ w)

theorem F3_integral_G_neg {τ : ℝ} :
    ∫ w, F3_G τ (-w) ∂(gaussianReal 0 1) = ∫ w, F3_G τ w ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x) (f := F3_G τ)
    (by fun_prop) (F3_G_continuous τ).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  exact h.symm

theorem F3_integral_G_sg {τ : ℝ} (b : Bool) :
    ∫ w, F3_G τ (F3_sg b * w) ∂(gaussianReal 0 1) = ∫ w, F3_G τ w ∂(gaussianReal 0 1) := by
  cases b
  · simp only [F3_sg, Bool.false_eq_true, if_false, neg_one_mul]; exact F3_integral_G_neg
  · simp [F3_sg]

theorem F3_loglik_planted {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (z : E m) :
    logLikelihood τ y (vertex y + τ • z) = ∑ i, F3_G τ (F3_sg (y i) * z i) := by
  rw [(F3_loglik_sum hτ y _).2]
  apply Finset.sum_congr rfl; intro i _
  unfold F3_G
  have hs := F3_sg_sq (y i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F3_vertex_apply]
  have e : -(2 * (F3_sg (y i) + τ * z i) * F3_sg (y i)) = -(2 * (1 + τ * (F3_sg (y i) * z i))) := by
    linear_combination (-2) * hs
  rw [← e]; rfl

theorem F3_integral_planted {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) :
    Integrable (fun z => logLikelihood τ y (vertex y + τ • z)) (stdGaussian (E m)) ∧
    ∫ z, logLikelihood τ y (vertex y + τ • z) ∂(stdGaussian (E m)) =
      m * ∫ w, F3_G τ w ∂(gaussianReal 0 1) := by
  simp_rw [F3_loglik_planted hτ y]
  rw [← map_pi_eq_stdGaussian]
  have hc : ∀ i, Continuous (fun z : E m => F3_G τ (F3_sg (y i) * z i)) := fun i =>
    (F3_G_continuous τ).comp (continuous_const.mul (by fun_prop))
  have hmeas : AEMeasurable (WithLp.toLp 2 : (Fin m → ℝ) → E m) (Measure.pi fun _ => gaussianReal 0 1) :=
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable
  have hint_i : ∀ i, Integrable (fun w : Fin m → ℝ => F3_G τ (F3_sg (y i) * w i))
      (Measure.pi fun _ => gaussianReal 0 1) := by
    intro i
    have hp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i
    have : Integrable (fun t : ℝ => F3_G τ (F3_sg (y i) * t)) (gaussianReal 0 1) := by
      cases h : y i
      · simp only [F3_sg, Bool.false_eq_true, if_false, neg_one_mul]
        have h2 := (integrable_map_measure (μ := gaussianReal 0 1) (f := fun x : ℝ => -x)
          (g := F3_G τ) (F3_G_continuous τ).aestronglyMeasurable (by fun_prop)).1
        rw [gaussianReal_map_neg, neg_zero] at h2
        exact h2 (F3_G_integrable hτ)
      · simpa [F3_sg] using F3_G_integrable hτ
    exact (hp.integrable_comp ((F3_G_continuous τ).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable).2 this
  constructor
  · rw [integrable_map_measure (Continuous.aestronglyMeasurable (continuous_finset_sum _ (fun i _ => hc i)))
      hmeas]
    exact integrable_finset_sum _ (fun i _ => hint_i i)
  · rw [integral_map hmeas (Continuous.aestronglyMeasurable (continuous_finset_sum _ (fun i _ => hc i)))]
    simp only [Function.comp, PiLp.toLp_apply]
    rw [integral_finset_sum _ (fun i _ => hint_i i)]
    have : ∀ i, ∫ w : Fin m → ℝ, F3_G τ (F3_sg (y i) * w i) ∂(Measure.pi fun _ => gaussianReal 0 1) =
        ∫ w, F3_G τ w ∂(gaussianReal 0 1) := by
      intro i
      have hp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i
      rw [← F3_integral_G_sg (τ := τ) (y i)]
      have h := integral_map (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
        (φ := Function.eval i) (f := fun t => F3_G τ (F3_sg (y i) * t))
        (measurable_pi_apply i).aemeasurable
        ((F3_G_continuous τ).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      rw [hp.map_eq] at h
      exact h.symm
    simp_rw [this]
    simp

theorem F3_integral_uniform_prod {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (s : Finset α) (ν : Measure β) [SFinite ν] (f : α × β → ℝ)
    (hf : ∀ y ∈ s, Integrable (fun z => f (y, z)) ν) :
    ∫ p, f p ∂((uniformFinset s).prod ν) = (s.card : ℝ)⁻¹ * ∑ y ∈ s, ∫ z, f (y, z) ∂ν := by
  unfold uniformFinset
  classical
  have hsum : (∑ y ∈ s, Measure.dirac y).prod ν = ∑ y ∈ s, (Measure.dirac y).prod ν := by
    clear hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]
  rw [Measure.prod_smul_left, hsum, integral_smul_measure, integral_finset_sum_measure]
  · simp only [Measure.dirac_prod, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl; intro y _
    rw [(measurableEmbedding_prodMk_left y).integral_map]
  · intro y hy
    rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left y).integrable_map_iff]
    exact hf y hy

theorem F3_informationLevel {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    informationLevel m τ = ∫ w, F3_G τ w ∂(gaussianReal 0 1) := by
  unfold informationLevel
  rw [F3_integral_uniform_prod _ _ (fun yz : Cube m × E m => logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2))
    (fun y _ => (F3_integral_planted hτ y).1)]
  simp_rw [(F3_integral_planted hτ _).2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < Fintype.card (Cube m) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem solution (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (y : Cube m) (x : E m), 0 < likelihood τ y x ∧
      logLikelihood τ y x = ∑ i, (Real.log 2 -
        Real.log (1 + Real.exp (-(2 * x i * (if y i then 1 else -1)) / τ ^ 2)))) ∧
    (∀ x : E m, ∑ y : Cube m, likelihood τ y x = 2 ^ m) ∧
    (1 ≤ m → informationLevel m τ =
      ∫ z, (Real.log 2 - Real.log (1 + Real.exp (-(2 * (1 + τ * z)) / τ ^ 2))) ∂(gaussianReal 0 1)) :=
  ⟨fun y x => F3_loglik_sum hτ y x, fun x => F3_sum_likelihood hτ x, fun hm => F3_informationLevel hm hτ⟩
