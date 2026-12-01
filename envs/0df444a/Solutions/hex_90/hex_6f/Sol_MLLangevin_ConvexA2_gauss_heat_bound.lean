-- Prove2me | solution 1 for MLLangevin.ConvexA2.gauss_heat_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:21:15.055766+00:00
-- url     : https://prove2.me/submissions/cf1bb709-6c76-4f9e-9f8f-4dbe7c84ea57

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h0 : (gaussianReal 0 v)[id] = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := v)
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 v) measurable_id.aemeasurable h0
  rw [variance_id_gaussianReal] at this
  rw [this]; rfl

theorem integrable_sq_gaussianReal (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {d : ℕ}

theorem measurable_toLp : Measurable (fun x : Fin d → ℝ => (WithLp.toLp 2 x : SDEState d)) := by
  fun_prop

theorem integrable_gaussInc_iff (s : ℝ) {F : SDEState d → ℝ} (hF : AEStronglyMeasurable F (gaussInc d s)) :
    Integrable F (gaussInc d s) ↔
      Integrable (fun x : Fin d → ℝ => F (WithLp.toLp 2 x))
        (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  exact integrable_map_measure hF measurable_toLp.aemeasurable

theorem integral_gaussInc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ)
    (F : SDEState d → G) (hF : AEStronglyMeasurable F (gaussInc d s)) :
    ∫ ξ, F ξ ∂gaussInc d s
      = ∫ x, F (WithLp.toLp 2 x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  rw [integral_map measurable_toLp.aemeasurable hF]

theorem integrable_norm_sq_gaussInc (s : ℝ) : Integrable (fun ξ : SDEState d => ‖ξ‖ ^ 2) (gaussInc d s) := by
  rw [integrable_gaussInc_iff s (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _)

theorem integral_norm_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) :
    ∫ ξ, ‖ξ‖ ^ 2 ∂gaussInc d s = d * s := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval
    (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _))]
  have : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop), integral_sq_gaussianReal, Real.coe_toNNReal _ hs]
  simp [this]

theorem integrable_gaussInc_id (s : ℝ) : Integrable (fun ξ : SDEState d => ξ) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_norm_sq_gaussInc s).add (integrable_const (1:ℝ)))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]

theorem integral_inner_gaussInc (s : ℝ) (v : SDEState d) :
    ∫ ξ, inner ℝ v ξ ∂gaussInc d s = 0 := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i) (by fun_prop), integral_mul_const,
      integral_id_gaussianReal, zero_mul]
  · exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i)
      ((memLp_id_gaussianReal 1).integrable le_rfl |>.mul_const _)

theorem integral_id_gaussInc (s : ℝ) : ∫ ξ, ξ ∂gaussInc d s = (0 : SDEState d) := by
  have h : ∀ v : SDEState d, inner ℝ v (∫ ξ, ξ ∂gaussInc d s) = 0 := fun v => by
    rw [← integral_inner (integrable_gaussInc_id s)]; exact integral_inner_gaussInc s v
  simpa using h (∫ ξ, ξ ∂gaussInc d s)

theorem integral_norm_add_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) (y : SDEState d) (c : ℝ) :
    ∫ ξ, ‖y + c • ξ‖ ^ 2 ∂gaussInc d s = ‖y‖ ^ 2 + c ^ 2 * (d * s) := by
  have e : ∀ ξ : SDEState d, ‖y + c • ξ‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * inner ℝ y ξ + c ^ 2 * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [e]
  have i1 : Integrable (fun ξ : SDEState d => inner ℝ y ξ) (gaussInc d s) :=
    (integrable_gaussInc_id s).const_inner y
  rw [integral_add (by fun_prop) ((integrable_norm_sq_gaussInc s).const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_gaussInc, integral_norm_sq_gaussInc s hs]
  simp

end

section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

theorem hasDerivAt_gaussianPDFReal (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have e : gaussianPDFReal 0 v = fun y => (√(2 * π * v))⁻¹ * rexp (-(2 * (v : ℝ))⁻¹ * y ^ 2) := by
    rw [gaussianPDFReal_def]; funext y; congr 2
    rcases eq_or_ne (v : ℝ) 0 with hv | hv
    · simp [hv]
    · field_simp; ring
  rw [e]
  have := (((hasDerivAt_pow 2 x).const_mul (-(2 * (v : ℝ))⁻¹)).exp).const_mul (√(2 * π * v))⁻¹
  refine this.congr_deriv ?_
  rcases eq_or_ne (v : ℝ) 0 with hv | hv
  · simp [hv]
  · field_simp; ring

theorem integrable_mul_gaussianPDFReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 v x) := by
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : (0 : ℝ) < v := by positivity
  have := (integrable_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹) (by positivity)).const_mul
    (√(2 * π * v))⁻¹
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal_def, sub_zero]
  rw [show -(x ^ 2) / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 by field_simp]
  ring

/-- Gaussian integration by parts (Stein's identity) for `𝒩(0, v)`. -/
theorem stein_gaussianReal (v : ℝ≥0) (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (C : ℝ) (hFb : ∀ x, |F x| ≤ C) (hF'b : ∀ x, |F' x| ≤ C) (hF'm : Measurable F') :
    ∫ x, x * F x ∂gaussianReal 0 v = v * ∫ x, F' x ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < v := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hp := integrable_gaussianPDFReal 0 v
  have hxp := integrable_mul_gaussianPDFReal v
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F) (v := gaussianPDFReal 0 v)
    (u' := F') (v' := fun x => -(x / v) * gaussianPDFReal 0 v x)
    (fun x _ => hF x) (fun x _ => hasDerivAt_gaussianPDFReal v x) ?_ ?_ ?_
  · have e1 : ∫ x, gaussianPDFReal 0 v x * (x * F x)
        = -(v : ℝ) * ∫ x, F x * (-(x / v) * gaussianPDFReal 0 v x) := by
      rw [← integral_const_mul]
      congr 1; funext x; field_simp
    rw [e1, ibp]
    have : ∫ x, F' x * gaussianPDFReal 0 v x = ∫ x, gaussianPDFReal 0 v x * F' x := by
      congr 1; funext x; ring
    rw [this]; ring
  · -- F * v' integrable
    refine Integrable.mono' ((hxp.norm.const_mul (C / v))) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    have hpn := gaussianPDFReal_nonneg 0 v x
    rw [abs_neg, abs_div, abs_of_pos hvpos, abs_of_nonneg hpn]
    have := hFb x
    have h0 : 0 ≤ |x| / v * gaussianPDFReal 0 v x := by positivity
    calc |F x| * (|x| / v * gaussianPDFReal 0 v x) ≤ C * (|x| / v * gaussianPDFReal 0 v x) :=
          mul_le_mul_of_nonneg_right this h0
      _ = C / v * (|x| * gaussianPDFReal 0 v x) := by ring
  · refine Integrable.mono' (hp.const_mul C) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
    exact mul_le_mul_of_nonneg_right (hF'b x) (gaussianPDFReal_nonneg 0 v x)
  · refine Integrable.mono' (hp.const_mul C) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
    exact mul_le_mul_of_nonneg_right (hFb x) (gaussianPDFReal_nonneg 0 v x)

theorem stein_pi_succ {n : ℕ} (v : ℝ≥0) (j : Fin (n + 1)) (G G' : (Fin (n + 1) → ℝ) → ℝ)
    (hG : ∀ x, HasDerivAt (fun t => G (Function.update x j t)) (G' x) (x j))
    (C : ℝ) (hGb : ∀ x, |G x| ≤ C) (hG'b : ∀ x, |G' x| ≤ C) (hGm : Measurable G)
    (hG'm : Measurable G') :
    ∫ x, x j * G x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v)
      = v * ∫ x, G' x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v) := by
  set μ : Fin (n + 1) → Measure ℝ := fun _ => gaussianReal 0 v
  have mp := measurePreserving_piFinSuccAbove μ j
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have key : ∀ f : (Fin (n + 1) → ℝ) → ℝ, ∫ x, f x ∂(Measure.pi μ)
      = ∫ p, f (e.symm p) ∂((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) :=
    fun f => (mp.symm.integral_comp' f).symm
  have keyI : ∀ f : (Fin (n + 1) → ℝ) → ℝ, Integrable f (Measure.pi μ) →
      Integrable (fun p => f (e.symm p)) ((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) :=
    fun f hf => by
      rw [← mp.symm.integrable_comp_emb e.symm.measurableEmbedding] at hf
      exact hf
  have hint1 : Integrable (fun x : Fin (n + 1) → ℝ => x j * G x) (Measure.pi μ) := by
    refine Integrable.mono' ((integrable_comp_eval (μ := μ) (i := j)
      ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl)).norm.mul_const C)
      (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, id]
    exact mul_le_mul_of_nonneg_left (hGb x) (abs_nonneg _)
  have hint2 : Integrable G' (Measure.pi μ) :=
    Integrable.mono' (integrable_const C) hG'm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hG'b x)
  rw [key, key G', integral_prod_symm _ (keyI _ hint1), integral_prod_symm _ (keyI _ hint2),
    ← integral_const_mul]
  congr 1; funext y
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_same]
  refine stein_gaussianReal v (fun t => G (Fin.insertNth j t y)) (fun t => G' (Fin.insertNth j t y))
    (fun t => ?_) C (fun t => hGb _) (fun t => hG'b _) (hG'm.comp ?_)
  · have := hG (Fin.insertNth j t y)
    simp only [Fin.update_insertNth, Fin.insertNth_apply_same] at this
    exact this
  · exact (e.symm.measurable).comp (measurable_id.prodMk measurable_const)

theorem stein_pi {d : ℕ} (v : ℝ≥0) (j : Fin d) (G G' : (Fin d → ℝ) → ℝ)
    (hG : ∀ x, HasDerivAt (fun t => G (Function.update x j t)) (G' x) (x j))
    (C : ℝ) (hGb : ∀ x, |G x| ≤ C) (hG'b : ∀ x, |G' x| ≤ C) (hGm : Measurable G)
    (hG'm : Measurable G') :
    ∫ x, x j * G x ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)
      = v * ∫ x, G' x ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := j.2; omega⟩
  exact stein_pi_succ v j G G' hG C hGb hG'b hGm hG'm

end


variable {d : ℕ}

theorem toLp_eq_sum (x : Fin d → ℝ) :
    (WithLp.toLp 2 x : SDEState d) = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
  ext i
  simp [Pi.single_apply]

theorem norm_single_one (j : Fin d) : ‖(EuclideanSpace.single j (1:ℝ) : SDEState d)‖ = 1 := by
  simp

theorem abs_iteratedFDeriv_two_single_le (g : SDEState d → ℝ) (y : SDEState d) (j : Fin d) :
    |iteratedFDeriv ℝ 2 g y ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 2 g y‖ := by
  have := (iteratedFDeriv ℝ 2 g y).le_opNorm ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
  simpa [Fin.prod_univ_two, norm_single_one] using this

/-- FTC along the segment, expanded in coordinates. -/
theorem ftc_coords (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (z : SDEState d) (c : ℝ)
    (x : Fin d → ℝ) :
    g (z + c • WithLp.toLp 2 x) - g z
      = ∫ τ in (0:ℝ)..1, c * ∑ j, x j *
          fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hpath : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => z + (τ * c) • (WithLp.toLp 2 x : SDEState d))
      (c • (WithLp.toLp 2 x : SDEState d)) τ := by
    intro τ
    have := ((hasDerivAt_id τ).mul_const c).smul_const (WithLp.toLp 2 x : SDEState d)
    simpa using this.const_add z
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ => g (z + (τ * c) • (WithLp.toLp 2 x : SDEState d)))
      (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • WithLp.toLp 2 x)) τ :=
    fun τ => (hdiff _).hasFDerivAt.comp_hasDerivAt τ (hpath τ)
  have hcont : Continuous (fun τ : ℝ =>
      fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • (WithLp.toLp 2 x : SDEState d))) := by
    fun_prop
  have hint : ∀ τ : ℝ, c * ∑ j, x j *
      fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
      = fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • (WithLp.toLp 2 x : SDEState d)) := by
    intro τ
    rw [map_smul, toLp_eq_sum x, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  simp_rw [hint]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
    (hcont.intervalIntegrable 0 1)]
  simp


theorem integrable_coord (s : ℝ) (j : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j) (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) :=
  integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := j)
    (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)

theorem hasDerivAt_update_path (z : SDEState d) (a : ℝ) (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => z + a • (WithLp.toLp 2 (Function.update x j t) : SDEState d))
      (a • EuclideanSpace.single j (1:ℝ)) t := by
  have e : (fun t : ℝ => z + a • (WithLp.toLp 2 (Function.update x j t) : SDEState d))
      = fun t => (z + a • (WithLp.toLp 2 (Function.update x j 0) : SDEState d))
          + (t * a) • EuclideanSpace.single j (1:ℝ) := by
    funext t
    ext i
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [e]
  have := ((hasDerivAt_id t).mul_const a).smul_const (EuclideanSpace.single j (1:ℝ) : SDEState d)
  have h2 : HasDerivAt (fun t : ℝ => (t * a) • (EuclideanSpace.single j (1:ℝ) : SDEState d))
      (a • EuclideanSpace.single j (1:ℝ)) t := by simpa using this
  exact h2.const_add _

/-- Stein step: `E[x_j ∂_j g(Y)] = s τ c E[∂_jj g(Y)]`. -/
theorem stein_step (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (M1 M2 : ℝ)
    (h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ M1) (h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M2)
    (s : ℝ) (z : SDEState d) (a : ℝ) (j : Fin d) :
    ∫ x, x j * fderiv ℝ g (z + a • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s.toNNReal * ∫ x, a * iteratedFDeriv ℝ 2 g (z + a • WithLp.toLp 2 x)
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc2 : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0)
  have hM2 : 0 ≤ M2 := (norm_nonneg _).trans (h2 0)
  refine stein_pi s.toNNReal j _ _ (fun x => ?_) (M1 + |a| * M2) (fun x => ?_) (fun x => ?_)
    (by fun_prop) (by fun_prop)
  · have hp := hasDerivAt_update_path z a x j (x j)
    have hc := (hd2 _).hasFDerivAt.comp_hasDerivAt (x j) hp
    have hcl := hc.clm_apply (hasDerivAt_const (x j) (EuclideanSpace.single j (1:ℝ) : SDEState d))
    refine hcl.congr_deriv ?_
    simp only [Function.update_eq_self, map_zero, add_zero, map_smul, smul_eq_mul,
      iteratedFDeriv_two_apply, Function.comp_apply]
    simp
  · have := (fderiv ℝ g (z + a • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
    rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
    have := h1 (z + a • WithLp.toLp 2 x)
    nlinarith [abs_nonneg a]
  · rw [abs_mul]
    have := abs_iteratedFDeriv_two_single_le g (z + a • WithLp.toLp 2 x) j
    have := h2 (z + a • WithLp.toLp 2 x)
    nlinarith [abs_nonneg a]


theorem heat_scalar (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (M1 M2 Λ : ℝ)
    (h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ M1) (h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M2)
    (hΛ : ∀ y, |∑ j : Fin d, iteratedFDeriv ℝ 2 g y
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]| ≤ Λ)
    (s : ℝ) (hs : 0 ≤ s) (c : ℝ) (z : SDEState d) :
    |∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z| ≤ c ^ 2 * s / 2 * Λ := by
  set P := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal) with hP
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgc : Continuous g := hdiff.continuous
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hc2 : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0)
  let F : (Fin d → ℝ) → ℝ → ℝ := fun x τ =>
    c * ∑ j, x j * fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
  have hFc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hFb : ∀ x τ, |F x τ| ≤ |c| * ∑ j, |x j| * M1 := by
    intro x τ
    simp only [F]
    rw [abs_mul]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    gcongr
    have := (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
    rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
    exact this.trans (h1 _)
  have hbint : Integrable (fun x : Fin d → ℝ => |c| * ∑ j, |x j| * M1) P :=
    (integrable_finsetSum _ fun j _ => ((integrable_coord s j).abs.mul_const M1)).const_mul _
  -- integrability of the increment
  have hdi : Integrable (fun x : Fin d → ℝ => g (z + c • WithLp.toLp 2 x) - g z) P := by
    refine Integrable.mono' hbint (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ftc_coords g hg z c x]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun τ => F x τ) (C := |c| * ∑ j, |x j| * M1) (fun τ _ => by
        rw [Real.norm_eq_abs]; exact hFb x τ)
    simpa [F] using this
  have hgi : Integrable (fun x : Fin d → ℝ => g (z + c • WithLp.toLp 2 x)) P := by
    have := hdi.add (integrable_const (g z))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  -- step 1
  have e1 : ∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z
      = ∫ x, (∫ τ in (0:ℝ)..1, F x τ) ∂P := by
    rw [integral_gaussInc s _ (by fun_prop)]
    rw [← hP]
    have : ∫ x, g (z + c • WithLp.toLp 2 x) ∂P - g z
        = ∫ x, (g (z + c • WithLp.toLp 2 x) - g z) ∂P := by
      rw [integral_sub hgi (integrable_const _)]; simp
    rw [this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => ftc_coords g hg z c x)
  -- step 2: Fubini
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have e2 : ∫ x, (∫ τ in (0:ℝ)..1, F x τ) ∂P = ∫ τ in (0:ℝ)..1, (∫ x, F x τ ∂P) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    refine Integrable.mono' (hbint.comp_fst _) hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hFb p.1 p.2
  -- step 3: Stein
  have e3 : ∀ τ : ℝ, ∫ x, F x τ ∂P = c * (s * ∫ x, (τ * c) * ∑ j, iteratedFDeriv ℝ 2 g
      (z + (τ * c) • WithLp.toLp 2 x) ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P) := by
    intro τ
    simp only [F]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => ?_)]
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ (fun j _ => ?_), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [stein_step g hg M1 M2 h1 h2 s z (τ * c) j, Real.coe_toNNReal _ hs]
      · refine Integrable.mono' (integrable_const (|τ * c| * M2)) (by fun_prop)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        gcongr
        exact (abs_iteratedFDeriv_two_single_le g _ j).trans (h2 _)
    · refine Integrable.mono' ((integrable_coord s j).abs.mul_const M1) (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      have := (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
      rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
      exact this.trans (h1 _)
  -- step 4: bound
  have e4 : ∀ τ ∈ Set.Ioc (0:ℝ) 1, ‖∫ x, F x τ ∂P‖ ≤ c ^ 2 * s * Λ * τ := by
    intro τ hτ
    rw [e3 τ, integral_const_mul]
    have hb : ‖∫ x, ∑ j, iteratedFDeriv ℝ 2 g (z + (τ * c) • WithLp.toLp 2 x)
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P‖ ≤ Λ := by
      refine (norm_integral_le_of_norm_le_const (C := Λ)
        (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]; exact hΛ _
    rw [Real.norm_eq_abs] at hb ⊢
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hτ.1]
    have : |c| * (s * (τ * |c| * |∫ x, ∑ j, iteratedFDeriv ℝ 2 g (z + (τ * c) • WithLp.toLp 2 x)
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P|))
        ≤ |c| * (s * (τ * |c| * Λ)) := by
      have : 0 ≤ τ * |c| := mul_nonneg hτ.1.le (abs_nonneg c)
      gcongr
    refine this.trans (le_of_eq ?_)
    rw [← sq_abs c]; ring
  rw [e1, e2, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun τ hτ => e4 τ hτ)
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 1)
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  simp; ring


theorem C2Bounded.bounds {b : SDEState d → SDEState d} (hb : C2Bounded b) :
    ∃ M, 0 ≤ M ∧ (∀ x, ‖fderiv ℝ b x‖ ≤ M) ∧ (∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ M) ∧
      ∀ u v, ‖b u - b v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨hcd, M, hM⟩ := hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  refine ⟨M, hM0, fun x => (hM x).1, fun x => (hM x).2, fun u v => ?_⟩
  have hdiff : Differentiable ℝ b := hcd.differentiable (by norm_num)
  have := lipschitzWith_of_nnnorm_fderiv_le (C := M.toNNReal) hdiff (fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM0]; exact (hM x).1)
  simpa [dist_eq_norm, Real.coe_toNNReal _ hM0] using this.dist_le_mul u v

theorem norm_lapVec_le {b : SDEState d → SDEState d} {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ M) (x : SDEState d) : ‖lapVec b x‖ ≤ d * M := by
  unfold lapVec
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j : Fin d, ‖iteratedFDeriv ℝ 2 b x ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]‖
      ≤ M := fun j => by
    have := (iteratedFDeriv ℝ 2 b x).le_opNorm ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_single_one, mul_one] at this
    exact this.trans (hM x)
  refine (Finset.sum_le_sum fun j _ => this j).trans ?_
  simp

theorem norm_lapVec_le_sqrt {b : SDEState d → SDEState d} (hb : C2Bounded b) (x : SDEState d) :
    ‖lapVec b x‖ ≤ Real.sqrt (lapNormSq b) := by
  obtain ⟨M, hM0, -, hM2, -⟩ := hb.bounds
  have hbdd : BddAbove (Set.range fun x => ‖lapVec b x‖ ^ 2) := by
    refine ⟨(d * M) ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lapVec_le hM2 y) 2
  have := le_ciSup hbdd x
  exact Real.le_sqrt_of_sq_le this

theorem integrable_comp_affine_gaussInc {b : SDEState d → SDEState d} (hb : C2Bounded b)
    (s c : ℝ) (z : SDEState d) :
    Integrable (fun ξ => b (z + c • ξ)) (gaussInc d s) := by
  obtain ⟨M, hM0, -, -, hL⟩ := hb.bounds
  have hcont : Continuous b := hb.1.continuous
  refine Integrable.mono' ((integrable_const ‖b z‖).add
    (((integrable_gaussInc_id (d := d) s).norm.const_mul (M * |c|))))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  have h := hL (z + c • ξ) z
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  simp only [Pi.add_apply]
  calc ‖b (z + c • ξ)‖ ≤ ‖b z‖ + ‖b (z + c • ξ) - b z‖ := by
        have := norm_add_le (b z) (b (z + c • ξ) - b z); simpa using this
    _ ≤ ‖b z‖ + M * (|c| * ‖ξ‖) := by gcongr
    _ = _ := by ring


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

/-- Gaussian heat bound, vector version: `|E b(z + cξ) − b(z)| ≤ (c² s/2) ‖Δb‖_∞`. -/
theorem solution {d : ℕ} {b : SDEState d → SDEState d} (hb : C2Bounded b) (s : ℝ) (hs : 0 ≤ s)
    (c : ℝ) (z : SDEState d) :
    ‖∫ ξ, b (z + c • ξ) ∂gaussInc d s - b z‖ ≤ c ^ 2 * s / 2 * Real.sqrt (lapNormSq b) := by
  obtain ⟨M, hM0, hM1, hM2, -⟩ := hb.bounds
  set w := ∫ ξ, b (z + c • ξ) ∂gaussInc d s - b z with hw
  let L : SDEState d →L[ℝ] ℝ := innerSL ℝ w
  let g : SDEState d → ℝ := fun y => L (b y)
  have hg : ContDiff ℝ 2 g := L.contDiff.comp hb.1
  have hdiff : Differentiable ℝ b := hb.1.differentiable (by norm_num)
  have hL : ‖L‖ = ‖w‖ := innerSL_apply_norm ℝ w
  have h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ ‖w‖ * M := fun y => by
    have : fderiv ℝ g y = L.comp (fderiv ℝ b y) :=
      (L.hasFDerivAt.comp y (hdiff y).hasFDerivAt).fderiv
    rw [this, ← hL]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hM1 y) (norm_nonneg _))
  have hit : ∀ y, iteratedFDeriv ℝ 2 g y = L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 b y) :=
    fun y => L.iteratedFDeriv_comp_left hb.1.contDiffAt le_rfl
  have h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ ‖w‖ * M := fun y => by
    rw [hit y, ← hL]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hM2 y) (norm_nonneg _))
  have hΛ : ∀ y, |∑ j : Fin d, iteratedFDeriv ℝ 2 g y
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]| ≤ ‖w‖ * Real.sqrt (lapNormSq b) := by
    intro y
    simp only [hit y, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [← map_sum]
    change |inner ℝ w (lapVec b y)| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_lapVec_le_sqrt hb y) (norm_nonneg _)
  have hs' := heat_scalar g hg _ _ _ h1 h2 hΛ s hs c z
  have hint := integrable_comp_affine_gaussInc hb s c z
  have e : ∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z = ‖w‖ ^ 2 := by
    simp only [g, L, innerSL_apply_apply]
    rw [integral_inner hint, ← inner_sub_right, ← hw, real_inner_self_eq_norm_sq]
  rw [e, abs_of_nonneg (sq_nonneg _)] at hs'
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖w‖ * ‖w‖ ≤ ‖w‖ * (c ^ 2 * s / 2 * Real.sqrt (lapNormSq b)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

