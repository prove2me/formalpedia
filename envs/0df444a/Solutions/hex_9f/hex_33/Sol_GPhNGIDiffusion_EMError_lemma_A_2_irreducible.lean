-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_2_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:54:21.79402+00:00
-- url     : https://prove2.me/submissions/2cbb465e-c2a0-4ecd-b76a-f2dcaafdb4a3

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace A2
open GPhNGIDiffusion.EMError

variable {d : ℕ}

abbrev E (d : ℕ) := EthierKurtz.SDEState d

lemma mv_mv (A B : Matrix (Fin d) (Fin d) ℝ) (v : E d) : mv A (mv B v) = mv (A * B) v := by
  simp [mv, Matrix.mulVec_mulVec]

lemma mv_one (v : E d) : mv (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  simp [mv]

lemma mv_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (mv A) := by
  have : mv A = fun v => Matrix.toEuclideanCLM (𝕜 := ℝ) A v := by
    funext v; rfl
  rw [this]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- Uniform ellipticity forces `σ` to be invertible. -/
lemma sigma_det_ne (M : Model d) : M.σ.det ≠ 0 := by
  obtain ⟨c, hc, hell⟩ := M.hell
  intro h0
  rw [← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨ξ, hξ, h⟩ := h0
  have h1 := hell ξ
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, dotProduct_zero] at h1
  have h2 : ξ ⬝ᵥ ξ = 0 := by
    have := dotProduct_self_star_nonneg ξ
    simp only [star_trivial] at this
    nlinarith
  exact hξ (dotProduct_self_eq_zero.1 h2)

lemma sigma_mul_inv (M : Model d) : M.σ * M.σ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (sigma_det_ne M))

/-- The Euler–Maruyama step map `z ↦ x + η b(x) + √η σ z`. -/
noncomputable def emMap (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : E d) (z : E d) :
    E d := x + η • b x + Real.sqrt η • mv σ z

lemma emMap_surj (M : Model d) (b : E d → E d) (η : ℝ) (hη : 0 < η) (x : E d) :
    Function.Surjective (emMap b M.σ η x) := by
  intro w
  refine ⟨mv M.σ⁻¹ ((Real.sqrt η)⁻¹ • (w - x - η • b x)), ?_⟩
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  simp only [emMap, mv_mv, sigma_mul_inv, mv_one, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

lemma emMap_cont (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Continuous (fun p : E d × E d => emMap b σ η p.1 p.2) := by
  unfold emMap
  have := mv_cont σ
  fun_prop

instance gaussianReal_openPos : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance stdGaussian_openPos : Measure.IsOpenPosMeasure (stdGaussian (E d)) := by
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)

lemma emStep_eq (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : E d) :
    emStep b σ η x = (stdGaussian (E d)).map (emMap b σ η x) := rfl

lemma emStep_measurable (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Measurable (emStep b σ η) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hc := emMap_cont b hb σ η
  have hS : MeasurableSet ((fun p : E d × E d => emMap b σ η p.1 p.2) ⁻¹' s) :=
    hc.measurable hs
  have key : ∀ x, emStep b σ η x s =
      stdGaussian (E d) (Prod.mk x ⁻¹' ((fun p : E d × E d => emMap b σ η p.1 p.2) ⁻¹' s)) := by
    intro x
    rw [emStep_eq, Measure.map_apply _ hs]
    · rfl
    · exact (hc.comp (Continuous.prodMk_right x)).measurable
  simp_rw [key]
  exact measurable_measure_prodMk_left hS

lemma emStep_univ (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (x : E d) : emStep b σ η x Set.univ = 1 := by
  rw [emStep_eq, Measure.map_apply _ MeasurableSet.univ]
  · simp
  · exact ((emMap_cont b hb σ η).comp (Continuous.prodMk_right x)).measurable

lemma emStep_open_pos (M : Model d) (b : E d → E d) (hb : Continuous b) (η : ℝ) (hη : 0 < η)
    (x : E d) {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) : 0 < emStep b M.σ η x U := by
  have hc : Continuous (emMap b M.σ η x) := (emMap_cont b hb M.σ η).comp (Continuous.prodMk_right x)
  rw [emStep_eq, Measure.map_apply hc.measurable hU.measurableSet]
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, hz⟩ := emMap_surj M b η hη x w
  exact (hU.preimage hc).measure_pos (stdGaussian (E d)) ⟨z, by simp [hz, hw]⟩

lemma emLaw_univ (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (x : E d) (k : ℕ) : emLaw b σ η (Measure.dirac x) k Set.univ = 1 := by
  induction k with
  | zero => simp [emLaw]
  | succ k ih =>
    simp only [emLaw]
    rw [Measure.bind_apply MeasurableSet.univ (emStep_measurable b hb σ η).aemeasurable]
    simp_rw [emStep_univ b hb σ η]
    simp [ih]

lemma emLaw_open_pos (M : Model d) (b : E d → E d) (hb : Continuous b) (η : ℝ) (hη : 0 < η)
    (x : E d) (k : ℕ) {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < emLaw b M.σ η (Measure.dirac x) (k + 1) U := by
  simp only [emLaw]
  rw [Measure.bind_apply hU.measurableSet (emStep_measurable b hb M.σ η).aemeasurable]
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (show Measurable fun z => emStep b M.σ η z U from
    (Measure.measurable_coe hU.measurableSet).comp (emStep_measurable b hb M.σ η))] at h0
  have h1 : emLaw b M.σ η (Measure.dirac x) k {z | emStep b M.σ η z U ≠ 0} = 0 := h0
  have h2 : {z | emStep b M.σ η z U ≠ 0} = Set.univ := by
    ext z; simp [(emStep_open_pos M b hb η hη z hU hne).ne']
  rw [h2, emLaw_univ b hb M.σ η x k] at h1
  exact one_ne_zero h1

lemma drift_cont (M : Model d) : Continuous M.drift := by
  unfold Model.drift
  have h1 : Continuous fun x : E d => Matrix.mulVec M.R (WithLp.ofLp x) :=
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  have h2 : Continuous fun x : E d => ∑ i, x i := by fun_prop
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem irreducible_main {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ k : ℕ, 1 ≤ k → ∀ (x y : EthierKurtz.SDEState d) (r : ℝ), 0 < r →
      0 < emLaw M.drift M.σ η (Measure.dirac x) k (Metric.closedBall y r) := by
  intro k hk x y r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (emLaw_open_pos M M.drift (drift_cont M) η hη x k Metric.isOpen_ball
    (Metric.nonempty_ball.2 hr)).trans_le (measure_mono Metric.ball_subset_closedBall)

end A2

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ k : ℕ, 1 ≤ k → ∀ (x y : EthierKurtz.SDEState d) (r : ℝ), 0 < r →
      0 < emLaw M.drift M.σ η (Measure.dirac x) k (Metric.closedBall y r) :=
  A2.irreducible_main M η hη
