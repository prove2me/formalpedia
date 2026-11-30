-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_4_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:24.727226+00:00
-- url     : https://prove2.me/submissions/79050dbf-fc18-456a-bc62-f52351e171ff

import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
import Theorems.hex_e9.hex_2f.Thm_GaussianMatrix_gaussian_concentration_vector

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

/-- per-coordinate information density -/
def F4_g (τ u : ℝ) : ℝ := Real.log 2 - Real.log (1 + Real.exp (-(2 * (1 + τ * u)) / τ ^ 2))

lemma F4_softplus_lip (a b : ℝ) :
    |Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b)| ≤ |a - b| := by
  have key : ∀ s s' : ℝ, s ≤ s' →
      Real.log (1 + Real.exp s') - Real.log (1 + Real.exp s) ≤ s' - s ∧
      0 ≤ Real.log (1 + Real.exp s') - Real.log (1 + Real.exp s) := by
    intro s s' h
    have h1 : 0 < 1 + Real.exp s := by positivity
    have h2 : 0 < 1 + Real.exp s' := by positivity
    constructor
    · have : 1 + Real.exp s' ≤ Real.exp (s' - s) * (1 + Real.exp s) := by
        have e1 : 1 ≤ Real.exp (s' - s) := Real.one_le_exp (by linarith)
        have e2 : Real.exp (s' - s) * Real.exp s = Real.exp s' := by
          rw [← Real.exp_add]; ring_nf
        nlinarith
      have := Real.log_le_log h2 this
      rw [Real.log_mul (by positivity) h1.ne', Real.log_exp] at this
      linarith
    · have : 1 + Real.exp s ≤ 1 + Real.exp s' := by
        have := Real.exp_le_exp.2 h; linarith
      have := Real.log_le_log h1 this
      linarith
  rcases le_total a b with h | h
  · obtain ⟨k1, k2⟩ := key a b h
    rw [abs_sub_comm, abs_of_nonneg k2, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact k1
  · obtain ⟨k1, k2⟩ := key b a h
    rw [abs_of_nonneg k2, abs_of_nonneg (by linarith)]
    exact k1

lemma F4_g_lip (τ : ℝ) (hτ : 0 < τ) (u v : ℝ) : |F4_g τ u - F4_g τ v| ≤ 2 / τ * |u - v| := by
  unfold F4_g
  have := F4_softplus_lip (-(2 * (1 + τ * u)) / τ ^ 2) (-(2 * (1 + τ * v)) / τ ^ 2)
  have e : -(2 * (1 + τ * u)) / τ ^ 2 - -(2 * (1 + τ * v)) / τ ^ 2 = (2 / τ) * (v - u) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (div_pos two_pos hτ), abs_sub_comm v u] at this
  calc _ = |Real.log (1 + Real.exp (-(2 * (1 + τ * u)) / τ ^ 2)) -
        Real.log (1 + Real.exp (-(2 * (1 + τ * v)) / τ ^ 2))| := by
          rw [abs_sub_comm]; congr 1; ring
    _ ≤ _ := this

lemma F4_g_cont (τ : ℝ) : Continuous (F4_g τ) := by
  unfold F4_g
  refine continuous_const.sub ?_
  refine Continuous.log (by fun_prop) (fun u => by positivity)

/-- sign flip isometry -/
def F4_flip {m : ℕ} (y : Cube m) : E m ≃ₗᵢ[ℝ] E m :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if y i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

lemma F4_flip_apply {m : ℕ} (y : Cube m) (z : E m) (i : Fin m) :
    (F4_flip y z) i = (if y i then 1 else -1) * z i := by
  unfold F4_flip
  simp only [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : y i <;> simp [h]

def F4_F {m : ℕ} (τ : ℝ) (w : E m) : ℝ := ∑ i, F4_g τ (w i)

lemma F4_F_cont {m : ℕ} (τ : ℝ) : Continuous (F4_F (m := m) τ) := by
  unfold F4_F
  refine continuous_finsetSum _ (fun i _ => (F4_g_cont τ).comp ?_)
  exact (PiLp.continuous_apply 2 _ i)

lemma F4_key {m : ℕ} (τ : ℝ) (hτ : 0 < τ) (y : Cube m) (z : E m) :
    logLikelihood τ y (vertex y + τ • z) = F4_F τ (F4_flip y z) := by
  rw [((infra_logLikelihood_coord m τ hτ).1 y _).2]
  unfold F4_F F4_g
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [F4_flip_apply]
  simp only [vertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : y i <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> ring_nf

lemma F4_lip {m : ℕ} (τ : ℝ) (hτ : 0 < τ) (f : (Fin m → ℝ) → ℝ)
    (hf : ∀ x, f x = ∑ i, F4_g τ (x i)) (x y : Fin m → ℝ) :
    |f x - f y| ≤ 2 * Real.sqrt m / τ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  rw [hf, hf, ← Finset.sum_sub_distrib]
  calc |∑ i, (F4_g τ (x i) - F4_g τ (y i))| ≤ ∑ i, |F4_g τ (x i) - F4_g τ (y i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 / τ * |x i - y i| := Finset.sum_le_sum (fun i _ => F4_g_lip τ hτ _ _)
    _ = 2 / τ * ∑ i, (1 : ℝ) * |x i - y i| := by rw [Finset.mul_sum]; simp
    _ ≤ 2 / τ * (Real.sqrt (∑ _i : Fin m, (1 : ℝ) ^ 2) * Real.sqrt (∑ i, |x i - y i| ^ 2)) := by
        gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, sq_abs]
        ring

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    ∀ τ : ℝ, 0 < τ →
      (∀ y y' : Cube m,
        (stdGaussian (E m)).map (fun z => logLikelihood τ y (vertex y + τ • z)) =
        (stdGaussian (E m)).map (fun z => logLikelihood τ y' (vertex y' + τ • z))) ∧
      (∀ y : Cube m,
        (∫ z, logLikelihood τ y (vertex y + τ • z) ∂(stdGaussian (E m))) =
          m * informationLevel m τ) ∧
      (∀ y : Cube m, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → ∀ t : ℝ, 0 ≤ t →
        (stdGaussian (E m)).real {z | t ≤
          sign * (logLikelihood τ y (vertex y + τ • z) - m * informationLevel m τ)} ≤
          Real.exp (-(τ ^ 2 * t ^ 2) / (8 * m))) := by
  intro τ hτ
  have hFm : Measurable (F4_F (m := m) τ) := (F4_F_cont τ).measurable
  -- law of the information density is the law of F under the standard Gaussian
  have hlaw : ∀ y : Cube m, (stdGaussian (E m)).map (fun z => logLikelihood τ y (vertex y + τ • z))
      = (stdGaussian (E m)).map (F4_F τ) := by
    intro y
    have : (fun z => logLikelihood τ y (vertex y + τ • z)) = F4_F τ ∘ (F4_flip y) := by
      funext z; exact F4_key τ hτ y z
    rw [this, ← Measure.map_map hFm (F4_flip y).continuous.measurable, stdGaussian_map]
  -- pass to the product measure
  set π := Measure.pi (fun _ : Fin m => gaussianReal 0 1) with hπ
  have hstd : stdGaussian (E m) = π.map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → E m) :=
    (PiLp.continuous_toLp 2 _).measurable
  set f : (Fin m → ℝ) → ℝ := fun x => ∑ i, F4_g τ (x i) with hfdef
  have hfF : ∀ x, F4_F τ (WithLp.toLp 2 x) = f x := by
    intro x; simp [F4_F, hfdef]
  set L : ℝ := 2 * Real.sqrt m / τ with hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hLpos : 0 < L := by positivity
  -- integrability of each coordinate term
  have hgi : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ => F4_g τ (x i)) π := by
    intro i
    have := (GaussianMatrix.gaussian_concentration_vector (ι := Fin m)
      (fun x => F4_g τ (x i)) (2 / τ) (by positivity) (fun x y => by
        calc |F4_g τ (x i) - F4_g τ (y i)| ≤ 2 / τ * |x i - y i| := F4_g_lip τ hτ _ _
          _ ≤ 2 / τ * Real.sqrt (∑ j, (x j - y j) ^ 2) := by
            gcongr
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (x j - y j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)))
      0 le_rfl).1
    exact this
  have hint_f : ∫ x, f x ∂π = m * ∫ u, F4_g τ u ∂(gaussianReal 0 1) := by
    rw [hfdef, integral_finsetSum _ (fun i _ => hgi i)]
    have : ∀ i : Fin m, ∫ x, F4_g τ (x i) ∂π = ∫ u, F4_g τ u ∂(gaussianReal 0 1) := by
      intro i
      rw [← (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (F4_g_cont τ).aestronglyMeasurable]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinfo := (infra_logLikelihood_coord m τ hτ).2.2 hm
  have hmean : ∫ w, F4_F τ w ∂(stdGaussian (E m)) = m * informationLevel m τ := by
    rw [hstd, integral_map htoLp.aemeasurable (F4_F_cont τ).aestronglyMeasurable]
    simp_rw [hfF]
    rw [hint_f, hinfo]; rfl
  have hintY : ∀ y : Cube m, ∫ z, logLikelihood τ y (vertex y + τ • z) ∂(stdGaussian (E m)) =
      m * informationLevel m τ := by
    intro y
    simp_rw [F4_key τ hτ y]
    rw [← integral_map (F4_flip y).continuous.measurable.aemeasurable
      (F4_F_cont τ).aestronglyMeasurable, stdGaussian_map, hmean]
  refine ⟨fun y y' => by rw [hlaw y, hlaw y'], hintY, ?_⟩
  intro y sign hsign t ht
  set c := (m : ℝ) * informationLevel m τ with hc
  -- reduce the event to one about F
  have hset : {z : E m | t ≤ sign * (logLikelihood τ y (vertex y + τ • z) - c)} =
      (F4_F τ ∘ F4_flip y) ⁻¹' {w | t ≤ sign * (w - c)} := by
    ext z; simp [F4_key τ hτ y z]
  have hmeasS : MeasurableSet {w : ℝ | t ≤ sign * (w - c)} :=
    measurableSet_le measurable_const (measurable_const.mul (measurable_id.sub measurable_const))
  have hμ : (stdGaussian (E m)) {z : E m | t ≤ sign * (logLikelihood τ y (vertex y + τ • z) - c)}
      = π {x | t ≤ sign * (f x - c)} := by
    rw [hset, ← Measure.map_apply (hFm.comp (F4_flip y).continuous.measurable) hmeasS,
      ← Measure.map_map hFm (F4_flip y).continuous.measurable, stdGaussian_map,
      Measure.map_apply hFm hmeasS, hstd, Measure.map_apply htoLp (hFm hmeasS)]
    rfl
  have hcf : c = ∫ x, f x ∂π := by
    rw [hc, hint_f, hinfo]; rfl
  -- concentration
  have hexp : Real.exp (-(t / L) ^ 2 / 2) = Real.exp (-(τ ^ 2 * t ^ 2) / (8 * m)) := by
    congr 1
    rw [hL, div_pow, div_pow, mul_pow, Real.sq_sqrt hm'.le]
    field_simp
    ring
  have hLip : ∀ x y : Fin m → ℝ, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2) :=
    F4_lip τ hτ f (fun x => rfl)
  have hbound : π {x | t ≤ sign * (f x - c)} ≤ ENNReal.ofReal (Real.exp (-(τ ^ 2 * t ^ 2) / (8 * m))) := by
    rcases hsign with rfl | rfl
    · have h := (GaussianMatrix.gaussian_concentration_vector f L hLpos hLip (t / L)
        (div_nonneg ht hLpos.le)).2
      rw [hexp] at h
      refine le_trans (measure_mono ?_) h
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [← hcf, mul_div_cancel₀ _ hLpos.ne']
      linarith
    · have h := (GaussianMatrix.gaussian_concentration_vector (fun x => -f x) L hLpos
        (fun x y => by rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hLip x y)
        (t / L) (div_nonneg ht hLpos.le)).2
      rw [hexp] at h
      refine le_trans (measure_mono ?_) h
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [integral_neg, ← hcf, mul_div_cancel₀ _ hLpos.ne']
      linarith
  rw [measureReal_def, hμ]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hbound
