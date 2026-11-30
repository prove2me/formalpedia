-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_score_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:40:43.194191+00:00
-- url     : https://prove2.me/submissions/619bb956-7130-4db0-9e2c-001b49cef0d2

import Definitions.hex_50.hex_7d.Def_ParallelDiffusionLB_NearIsotropic_Codebook

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

theorem F3_gd_pos {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (v : E d) : 0 < gaussianDensity d τ v := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * τ := mul_pos (Real.sqrt_pos.2 (by positivity)) hτ
  positivity

theorem F3_gd_hasFDerivAt {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (c x : E d) :
    HasFDerivAt (fun x => gaussianDensity d τ (x - c))
      (gaussianDensity d τ (x - c) • ((-(τ ^ 2)⁻¹) • innerSL ℝ (x - c))) x := by
  unfold gaussianDensity
  simp only [div_eq_mul_inv]
  have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq
  have h2 := ((h1.neg).mul_const (2 * τ ^ 2)⁻¹).exp.const_mul ((Real.sqrt (2 * Real.pi) * τ) ^ (-(d : ℤ)))
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply,
    id, Pi.neg_apply]
  have hτ2 : τ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem F3_hasGrad_logsum {d : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → E d)
    (a : ℝ) (ha : 0 < a) (τ : ℝ) (hτ : 0 < τ) (x : E d) :
    HasGradientAt (fun x => Real.log (a * ∑ i ∈ s, gaussianDensity d τ (x - c i)))
      ((τ ^ 2)⁻¹ • ((∑ i ∈ s, gaussianDensity d τ (x - c i))⁻¹ •
        (∑ i ∈ s, gaussianDensity d τ (x - c i) • c i) - x)) x := by
  set D := ∑ i ∈ s, gaussianDensity d τ (x - c i) with hD
  have hDpos : 0 < D := Finset.sum_pos (fun i _ => F3_gd_pos hτ _) hs
  have hsum := HasFDerivAt.fun_sum (u := s) (fun i _ => F3_gd_hasFDerivAt hτ (c i) x)
  have hlog := (hsum.const_mul a).log (by positivity)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_smul_left, inner_sub_left, inner_smul_left, sum_inner]
  simp only [inner_smul_left, conj_trivial, inner_sub_right, real_inner_comm v]
  rw [← hD]
  have hτ2 : τ ^ 2 ≠ 0 := by positivity
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hD]
  field_simp
  have key : τ ^ 2 * ∑ i ∈ s, -(gaussianDensity d τ (x - c i) * ⟪v, c i⟫ / τ ^ 2) =
      -∑ i ∈ s, ⟪v, gaussianDensity d τ (x - c i) • c i⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_right]
    field_simp
  linarith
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
  rw [integral_map F3_vertex_measurable.aemeasurable
    (f := fun y => gaussianDensity m τ (x - y))
    ((F3_gd_continuous m τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  · exact F3_integral_uniformFinset S _

theorem F3_smoothDensity_uniformFinset {d : ℕ} (C : Finset (E d)) (τ : ℝ) (x : E d) :
    smoothDensity (uniformFinset C) τ x = (C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c) := by
  unfold smoothDensity; exact F3_integral_uniformFinset C _

theorem F3_score_uniform {d : ℕ} (C : Finset (E d)) (hC : C.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (x : E d) :
    HasGradientAt (fun x => Real.log (smoothDensity (uniformFinset C) τ x))
      (score (uniformFinset C) τ x) x ∧
    score (uniformFinset C) τ x = (τ ^ 2)⁻¹ •
      ((∑ c ∈ C, gaussianDensity d τ (x - c))⁻¹ • (∑ c ∈ C, gaussianDensity d τ (x - c) • c) - x) := by
  have hfun : (fun x => Real.log (smoothDensity (uniformFinset C) τ x)) =
      fun x => Real.log ((C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - (fun c => c) c)) := by
    funext y; rw [F3_smoothDensity_uniformFinset]
  have h := F3_hasGrad_logsum C hC (fun c => c) (C.card : ℝ)⁻¹
    (by have := hC.card_pos; positivity) τ hτ x
  have hs : score (uniformFinset C) τ x = (τ ^ 2)⁻¹ •
      ((∑ c ∈ C, gaussianDensity d τ (x - c))⁻¹ • (∑ c ∈ C, gaussianDensity d τ (x - c) • c) - x) := by
    unfold score; rw [hfun]; exact h.gradient
  refine ⟨?_, hs⟩
  rw [hs, hfun]; exact h

theorem F3_score_codePrior {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (x : E m) :
    score (codePrior T) τ x = (τ ^ 2)⁻¹ •
      ((∑ y ∈ T, gaussianDensity m τ (x - vertex y))⁻¹ •
        (∑ y ∈ T, gaussianDensity m τ (x - vertex y) • vertex y) - x) := by
  have hfun : (fun x => Real.log (smoothDensity (codePrior T) τ x)) =
      fun x => Real.log ((T.card : ℝ)⁻¹ * ∑ y ∈ T, gaussianDensity m τ (x - vertex y)) := by
    funext y; rw [F3_smoothDensity_codePrior]
  have h := F3_hasGrad_logsum T hT vertex (T.card : ℝ)⁻¹
    (by have := hT.card_pos; positivity) τ hτ x
  unfold score; rw [hfun]; exact h.gradient

theorem F3_norm_vertex {m : ℕ} (y : Cube m) : ‖vertex y‖ = Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [vertex]

theorem F3_postmean_norm {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (x : E m) :
    ‖(∑ y ∈ T, gaussianDensity m τ (x - vertex y))⁻¹ •
        (∑ y ∈ T, gaussianDensity m τ (x - vertex y) • vertex y)‖ ≤ Real.sqrt m := by
  set D := ∑ y ∈ T, gaussianDensity m τ (x - vertex y) with hD
  have hDpos : 0 < D := Finset.sum_pos (fun i _ => F3_gd_pos hτ _) hT
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hDpos.le)]
  have : ‖∑ y ∈ T, gaussianDensity m τ (x - vertex y) • vertex y‖ ≤ D * Real.sqrt m := by
    calc _ ≤ ∑ y ∈ T, ‖gaussianDensity m τ (x - vertex y) • vertex y‖ := norm_sum_le _ _
      _ = ∑ y ∈ T, gaussianDensity m τ (x - vertex y) * Real.sqrt m := by
          apply Finset.sum_congr rfl; intro y _
          rw [norm_smul, F3_norm_vertex, Real.norm_of_nonneg (F3_gd_pos hτ _).le]
      _ = D * Real.sqrt m := by rw [← Finset.sum_mul]
  calc D⁻¹ * _ ≤ D⁻¹ * (D * Real.sqrt m) := by gcongr
    _ = Real.sqrt m := by field_simp

theorem F3_blockScore_sub_nullScore {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ)
    (hτ : 0 < τ) (x : E m) :
    ‖blockScore S τ x - nullScore m τ x‖ ≤ 2 * Real.sqrt m / τ ^ 2 := by
  have h1 := F3_score_codePrior S hS τ hτ x
  have h0 := F3_score_codePrior (Finset.univ : Finset (Cube m)) Finset.univ_nonempty τ hτ x
  unfold blockScore nullScore
  rw [show cubePrior m = codePrior (Finset.univ : Finset (Cube m)) from rfl, h1, h0, ← smul_sub,
    sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have a1 := F3_postmean_norm S hS τ hτ x
  have a0 := F3_postmean_norm (Finset.univ : Finset (Cube m)) Finset.univ_nonempty τ hτ x
  calc (τ ^ 2)⁻¹ * ‖_ - _‖ ≤ (τ ^ 2)⁻¹ * (Real.sqrt m + Real.sqrt m) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add a1 a0)
    _ = 2 * Real.sqrt m / τ ^ 2 := by ring

theorem solution {d : ℕ} (C : Finset (E d)) (hC : C.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (x : E d) :
    HasGradientAt (fun x => Real.log (smoothDensity (uniformFinset C) τ x))
      (score (uniformFinset C) τ x) x ∧
    score (uniformFinset C) τ x = (τ ^ 2)⁻¹ •
      ((∑ c ∈ C, gaussianDensity d τ (x - c))⁻¹ • (∑ c ∈ C, gaussianDensity d τ (x - c) • c) - x) :=
  F3_score_uniform C hC τ hτ x
