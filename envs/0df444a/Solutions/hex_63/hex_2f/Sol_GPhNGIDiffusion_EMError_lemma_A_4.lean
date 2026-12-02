-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:36:13.901631+00:00
-- url     : https://prove2.me/submissions/47c9ed0e-4a12-4242-ad25-57a9d00bbd53

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov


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


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2

/-- the standard normal density `φ` -/
noncomputable abbrev φ0 : ℝ → ℝ := gaussianPDFReal 0 1

lemma phi_eq (x : ℝ) : φ0 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [φ0, gaussianPDFReal]

lemma phi_cont : Continuous φ0 := by
  have : φ0 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := funext phi_eq
  rw [this]; fun_prop

lemma phi_nonneg (x : ℝ) : 0 ≤ φ0 x := gaussianPDFReal_nonneg _ _ _

lemma phi_deriv (t r : ℝ) :
    HasDerivAt (fun r => φ0 (t - r)) ((t - r) * φ0 (t - r)) r := by
  have hf : (fun r => φ0 (t - r)) = fun r => (√(2 * Real.pi))⁻¹ * Real.exp (-((t - r) ^ 2) / 2) :=
    funext fun r => phi_eq _
  rw [hf, phi_eq]
  have h1 : HasDerivAt (fun r => -((t - r) ^ 2) / 2) (t - r) r := by
    have h0 : HasDerivAt (fun r => t - r) (-1) r := (hasDerivAt_id r).const_sub t
    exact ((h0.pow 2).neg.div_const 2).congr_deriv (by push_cast; ring)
  exact ((h1.exp).const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)

/-- `E|ξ| ≤ 1` for a standard normal `ξ`, as a Lebesgue integral of `|t| φ(t)`. -/
lemma abs_moment_le : ∫⁻ t, ENNReal.ofReal |t * φ0 t| ≤ 1 := by
  have h1 : ∀ t, ENNReal.ofReal |t * φ0 t| = gaussianPDF 0 1 t * ENNReal.ofReal |t| := by
    intro t
    rw [abs_mul, abs_of_nonneg (phi_nonneg t), mul_comm, ENNReal.ofReal_mul (phi_nonneg t)]
    rfl
  simp_rw [h1]
  rw [show ∫⁻ t, gaussianPDF 0 1 t * ENNReal.ofReal |t|
      = ∫⁻ t, ENNReal.ofReal |t| ∂(volume.withDensity (gaussianPDF 0 1)) from
    (lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)).symm,
    ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hint : Integrable (fun t : ℝ => (1 + t ^ 2) / 2) (gaussianReal 0 1) := by
    have h2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact ((integrable_const 1).add h2).div_const 2
  calc ∫⁻ t, ENNReal.ofReal |t| ∂gaussianReal 0 1
      ≤ ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / 2) ∂gaussianReal 0 1 := by
        apply lintegral_mono; intro t
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    _ = ENNReal.ofReal (∫ t, (1 + t ^ 2) / 2 ∂gaussianReal 0 1) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity)).symm
    _ = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simp only [integral_id_gaussianReal] at hv
        have h2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 2).integrable_sq
        rw [integral_div, integral_add (integrable_const 1) h2]
        have : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
          simpa using hv
        simp [this]

/-- `∫ |φ(t-a) - φ(t)| dt ≤ |a|` -/
lemma shift_L1 (a : ℝ) :
    ∫⁻ t, ENNReal.ofReal |φ0 (t - a) - φ0 t| ≤ ENNReal.ofReal |a| := by
  set ψ : ℝ → ℝ := fun s => s * φ0 s with hψ
  have hψc : Continuous ψ := continuous_id.mul phi_cont
  -- pointwise bound
  have hpt : ∀ t, ENNReal.ofReal |φ0 (t - a) - φ0 t|
      ≤ ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| := by
    intro t
    have hcont : Continuous fun r => ψ (t - r) := hψc.comp (continuous_const.sub continuous_id)
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
      (f := fun r => φ0 (t - r)) (f' := fun r => ψ (t - r))
      (fun r _ => phi_deriv t r) (hcont.intervalIntegrable _ _)
    simp only [sub_zero] at hF
    rw [← hF]
    have h2 := intervalIntegral.norm_integral_le_abs_integral_norm
      (a := (0 : ℝ)) (b := a) (f := fun r => ψ (t - r)) (μ := volume)
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc] at h2
    rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h2
    rw [Real.norm_eq_abs] at h2
    calc ENNReal.ofReal |∫ r in (0 : ℝ)..a, ψ (t - r)|
        ≤ ENNReal.ofReal (∫ r in uIoc 0 a, ‖ψ (t - r)‖) := ENNReal.ofReal_le_ofReal h2
      _ = ∫⁻ r in uIoc 0 a, ENNReal.ofReal ‖ψ (t - r)‖ := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact ((hcont.norm.integrableOn_uIcc (a := 0) (b := a)).mono_set
              uIoc_subset_uIcc)
          · exact ae_of_all _ fun _ => norm_nonneg _
      _ ≤ ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| :=
          lintegral_mono_set uIoc_subset_uIcc
  have hmeas : Measurable (Function.uncurry fun (t r : ℝ) => ENNReal.ofReal |ψ (t - r)|) := by
    apply Measurable.ennreal_ofReal
    exact (hψc.comp (continuous_fst.sub continuous_snd)).abs.measurable
  calc ∫⁻ t, ENNReal.ofReal |φ0 (t - a) - φ0 t|
      ≤ ∫⁻ t, ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| := lintegral_mono hpt
    _ = ∫⁻ r in uIcc 0 a, ∫⁻ t, ENNReal.ofReal |ψ (t - r)| :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ r in uIcc 0 a, ∫⁻ t, ENNReal.ofReal |ψ t| := by
        congr 1; funext r
        exact lintegral_sub_right_eq_self (fun t => ENNReal.ofReal |ψ t|) r
    _ ≤ ∫⁻ r in uIcc 0 a, 1 := lintegral_mono fun r => abs_moment_le
    _ = ENNReal.ofReal |a| := by
        rw [setLIntegral_const, one_mul, Real.volume_interval, sub_zero]

/-- One-dimensional shift estimate: `|E G(ξ + a) - E G(ξ)| ≤ K |a|` for `|G| ≤ K`. -/
lemma shift1 (G : ℝ → ℝ) (hG : Measurable G) (K : ℝ) (hK : ∀ t, |G t| ≤ K) (a : ℝ) :
    |∫ t, G (t + a) ∂gaussianReal 0 1 - ∫ t, G t ∂gaussianReal 0 1| ≤ K * |a| := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hmap : ∫ t, G (t + a) ∂gaussianReal 0 1 = ∫ t, G t ∂gaussianReal a 1 := by
    rw [← integral_map (by fun_prop) hG.aestronglyMeasurable, gaussianReal_map_add_const,
      zero_add]
  rw [hmap, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpa : ∀ t, gaussianPDFReal a 1 t = φ0 (t - a) := by
    intro t; simp [φ0, gaussianPDFReal_sub]
  simp_rw [hpa, smul_eq_mul]
  have hbdd : ∀ t, ‖G t‖ ≤ K := fun t => by rw [Real.norm_eq_abs]; exact hK t
  have hi1 : Integrable (fun t => φ0 (t - a) * G t) := by
    have : Integrable (fun t => φ0 (t - a)) :=
      (integrable_gaussianPDFReal a 1).congr (ae_of_all _ hpa)
    exact this.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hbdd)
  have hi0 : Integrable (fun t => φ0 t * G t) :=
    (integrable_gaussianPDFReal 0 1).mul_bdd hG.aestronglyMeasurable (ae_of_all _ hbdd)
  rw [← integral_sub hi1 hi0]
  have hD : Integrable (fun t => |φ0 (t - a) - φ0 t|) := by
    have h1 : Integrable (fun t => φ0 (t - a)) :=
      (integrable_gaussianPDFReal a 1).congr (ae_of_all _ hpa)
    exact (h1.sub (integrable_gaussianPDFReal 0 1)).abs
  calc |∫ t, (φ0 (t - a) * G t - φ0 t * G t)|
      ≤ ∫ t, |φ0 (t - a) * G t - φ0 t * G t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * |φ0 (t - a) - φ0 t| := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hD.const_mul K)
        refine ae_of_all _ fun t => ?_
        show |φ0 (t - a) * G t - φ0 t * G t| ≤ K * |φ0 (t - a) - φ0 t|
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK t) (abs_nonneg _)
    _ = K * ∫ t, |φ0 (t - a) - φ0 t| := integral_const_mul _ _
    _ ≤ K * |a| := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
          hD.aestronglyMeasurable]
        rw [← ENNReal.toReal_ofReal (abs_nonneg a)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (shift_L1 a)

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2

/-- product standard Gaussian on `Fin d → ℝ` -/
noncomputable abbrev Γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma int_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → ℝ) (hH : Measurable H) (K : ℝ) (hK : ∀ z, |H z| ≤ K) : Integrable H μ :=
  Integrable.of_bound hH.aestronglyMeasurable K (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hK z)

lemma insertNth_shift {n : ℕ} (i : Fin (n + 1)) (t a : ℝ) (w : Fin n → ℝ) :
    (Fin.insertNth i t w : Fin (n + 1) → ℝ) + Pi.single i a = Fin.insertNth i (t + a) w := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [(Fin.succAbove_ne i k)]

/-- shifting a single coordinate of the product Gaussian -/
lemma shiftCoord {d : ℕ} (H : (Fin d → ℝ) → ℝ) (hH : Measurable H) (K : ℝ)
    (hK : ∀ z, |H z| ≤ K) (i : Fin d) (a : ℝ) :
    |∫ z, H (z + Pi.single i a) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * |a| := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
  set ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hsh : Measurable fun z : Fin (n + 1) → ℝ => H (z + Pi.single i a) :=
    hH.comp (measurable_id.add_const _)
  have hΓ : Γ (n + 1) = Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 := rfl
  have e1 : ∫ z, H (z + Pi.single i a) ∂Γ (n + 1)
      = ∫ p, H (Fin.insertNth i (p.1 + a) p.2) ∂ν := by
    rw [hΓ]
    refine (hmp.integral_comp' (fun z => H (z + Pi.single i a))).symm.trans ?_
    congr 1; funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp [insertNth_shift]
  have e0 : ∫ z, H z ∂Γ (n + 1) = ∫ p, H (Fin.insertNth i p.1 p.2) ∂ν := by
    rw [hΓ]
    refine (hmp.integral_comp' H).symm.trans ?_
    congr 1
  have hins : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable
  have hm1 : Measurable fun p : ℝ × (Fin n → ℝ) => H (Fin.insertNth i (p.1 + a) p.2) :=
    hH.comp (hins.comp (measurable_fst.add_const a |>.prodMk measurable_snd))
  have hm0 : Measurable fun p : ℝ × (Fin n → ℝ) => H (Fin.insertNth i p.1 p.2) := hH.comp hins
  have hi1 := int_bdd ν _ hm1 K (fun p => hK _)
  have hi0 := int_bdd ν _ hm0 K (fun p => hK _)
  rw [e1, e0, integral_prod_symm _ hi1, integral_prod_symm _ hi0,
    ← integral_sub hi1.integral_prod_right hi0.integral_prod_right]
  have hpt : ∀ w : Fin n → ℝ, ‖∫ t, H (Fin.insertNth i (t + a) w) ∂gaussianReal 0 1
      - ∫ t, H (Fin.insertNth i t w) ∂gaussianReal 0 1‖ ≤ K * |a| := by
    intro w
    rw [Real.norm_eq_abs]
    exact shift1 (fun t => H (Fin.insertNth i t w))
      (hm0.comp (measurable_id.prodMk measurable_const)) K (fun t => hK _) a
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (ae_of_all _ hpt)
  simpa using this

/-- shifting the product Gaussian by a vector `v`: `|E H(ζ+v) - E H(ζ)| ≤ K ∑ |vᵢ|` -/
lemma shiftVec {d : ℕ} (K : ℝ) (v : Fin d → ℝ) :
    ∀ H : (Fin d → ℝ) → ℝ, Measurable H → (∀ z, |H z| ≤ K) →
      |∫ z, H (z + v) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * ∑ i, |v i| := by
  suffices h : ∀ s : Finset (Fin d), ∀ H : (Fin d → ℝ) → ℝ, Measurable H → (∀ z, |H z| ≤ K) →
      |∫ z, H (z + ∑ i ∈ s, Pi.single i (v i)) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * ∑ i ∈ s, |v i| by
    intro H hH hK
    have := h Finset.univ H hH hK
    rwa [Finset.univ_sum_single] at this
  intro s
  induction s using Finset.induction_on with
  | empty => intro H _ _; simp
  | insert i s hi ih =>
    intro H hH hK
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    set w := ∑ j ∈ s, Pi.single j (v j)
    have h1 := shiftCoord (fun z => H (z + w)) (hH.comp (measurable_id.add_const _)) K
      (fun z => hK _) i (v i)
    have h2 := ih H hH hK
    have e : ∀ z : Fin d → ℝ, z + (Pi.single i (v i) + w) = z + Pi.single i (v i) + w := by
      intro z; abel
    simp_rw [e]
    calc |∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H z ∂Γ d|
        = |(∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H (z + w) ∂Γ d)
            + (∫ z, H (z + w) ∂Γ d - ∫ z, H z ∂Γ d)| := by congr 1; ring
      _ ≤ |∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H (z + w) ∂Γ d|
            + |∫ z, H (z + w) ∂Γ d - ∫ z, H z ∂Γ d| := abs_add_le _ _
      _ ≤ K * |v i| + K * ∑ j ∈ s, |v j| := add_le_add h1 h2
      _ = K * (|v i| + ∑ j ∈ s, |v j|) := by ring

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2
open GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

/-! ### operator norms -/

lemma mv_clm (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) :
    mv A v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v := rfl

lemma opNorm_bdd (A : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove {r : ℝ | ∃ u : E d, ‖u‖ = 1 ∧ r = ‖mv A u‖} := by
  refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u
  rw [hu, mul_one] at this
  rw [mv_clm]; exact this

lemma opNorm_nonneg' (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ opNorm A :=
  Real.sSup_nonneg (by rintro r ⟨u, -, rfl⟩; exact norm_nonneg _)

lemma le_opNorm' (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) : ‖mv A v‖ ≤ opNorm A * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [mv_clm, map_zero]; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u : E d := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
  have h1 : ‖mv A u‖ ≤ opNorm A := le_csSup (opNorm_bdd A) ⟨u, hu, rfl⟩
  have h2 : mv A v = ‖v‖ • mv A u := by
    simp only [mv_clm, u, map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [h2, norm_smul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hn.le

lemma one_le_opNorm (M : Model d) (hd : 0 < d) : 1 ≤ opNorm M.σ⁻¹ * opNorm M.σ := by
  set u : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hinv : M.σ⁻¹ * M.σ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (sigma_det_ne M))
  have h1 : u = mv M.σ⁻¹ (mv M.σ u) := by rw [mv_mv, hinv, mv_one]
  calc (1 : ℝ) = ‖u‖ := hu.symm
    _ = ‖mv M.σ⁻¹ (mv M.σ u)‖ := by rw [← h1]
    _ ≤ opNorm M.σ⁻¹ * ‖mv M.σ u‖ := le_opNorm' _ _
    _ ≤ opNorm M.σ⁻¹ * (opNorm M.σ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm' _ _) (opNorm_nonneg' _)
    _ = opNorm M.σ⁻¹ * opNorm M.σ := by rw [hu, mul_one]

/-! ### Lipschitz property of the drift with constant `C_op` -/

lemma drift_sub' (M : Model d) (y z : E d) :
    M.drift y - M.drift z = -mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) •
      WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  ext i
  simp only [Model.drift, mv, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma mv_rank_one (M : Model d) (v : E d) :
    mv ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * Matrix.of (fun i _ => M.p i)) v =
      (∑ i, v i) • WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  have h : Matrix.of (fun i (_ : Fin d) => M.p i) *ᵥ WithLp.ofLp v = (∑ i, v i) • M.p := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [mv, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  rfl

lemma drift_lip_Cop (M : Model d) (y z : E d) :
    ‖M.drift y - M.drift z‖ ≤ M.Cop * ‖y - z‖ := by
  set W : E d := WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p)
  rw [drift_sub']
  have h1 : |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ |∑ i, (y - z) i| := by
    have : ∑ i, (y - z) i = ∑ i, y i - ∑ i, z i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [this, max_comm 0 (∑ i, y i), max_comm 0 (∑ i, z i)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |∑ i, (y - z) i| * ‖W‖ ≤
      opNorm ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * Matrix.of (fun i _ => M.p i))
        * ‖y - z‖ := by
    have := le_opNorm' ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      Matrix.of (fun i _ => M.p i)) (y - z)
    rw [mv_rank_one, norm_smul, Real.norm_eq_abs] at this
    exact this
  calc ‖-mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) • W‖
      ≤ ‖mv M.R (y - z)‖ + |max 0 (∑ i, y i) - max 0 (∑ i, z i)| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ opNorm M.R * ‖y - z‖ + |∑ i, (y - z) i| * ‖W‖ := by
        gcongr
        exact le_opNorm' _ _
    _ ≤ opNorm M.R * ‖y - z‖ + opNorm ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          Matrix.of (fun i _ => M.p i)) * ‖y - z‖ := by gcongr
    _ = M.Cop * ‖y - z‖ := by rw [Model.Cop]; ring

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := add_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)

lemma mean_lip (M : Model d) (η : ℝ) (hη : 0 < η) (x y : E d) :
    ‖(x + η • M.drift x) - (y + η • M.drift y)‖ ≤ (1 + M.Cop * η) * ‖x - y‖ := by
  have e : (x + η • M.drift x) - (y + η • M.drift y) = (x - y) + η • (M.drift x - M.drift y) := by
    rw [smul_sub]; abel
  rw [e]
  calc ‖(x - y) + η • (M.drift x - M.drift y)‖
      ≤ ‖x - y‖ + η * ‖M.drift x - M.drift y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    _ ≤ ‖x - y‖ + η * (M.Cop * ‖x - y‖) := by gcongr; exact drift_lip_Cop M x y
    _ = (1 + M.Cop * η) * ‖x - y‖ := by ring

/-! ### Gaussian shift on the Euclidean space -/

lemma stdG_shift (h : E d → ℝ) (hh : Measurable h) (K : ℝ) (hK : ∀ z, |h z| ≤ K) (u : E d) :
    |∫ ξ, h (ξ + u) ∂stdGaussian (E d) - ∫ ξ, h ξ ∂stdGaussian (E d)| ≤ K * ∑ i, |u i| := by
  have hm : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) := (PiLp.continuous_toLp 2 _).measurable
  rw [← map_pi_eq_stdGaussian]
  have e1 : ∫ ξ, h (ξ + u) ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2))
      = ∫ ζ, h (WithLp.toLp 2 ζ + u) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    integral_map hm.aemeasurable (hh.comp (measurable_id.add_const u)).aestronglyMeasurable
  have e0 : ∫ ξ, h ξ ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2))
      = ∫ ζ, h (WithLp.toLp 2 ζ) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    integral_map hm.aemeasurable hh.aestronglyMeasurable
  rw [e1, e0]
  have e : ∀ ζ : Fin d → ℝ, WithLp.toLp 2 ζ + u = WithLp.toLp 2 (ζ + WithLp.ofLp u) := by
    intro ζ; rfl
  simp_rw [e]
  have := shiftVec K (WithLp.ofLp u) (fun ζ => h (WithLp.toLp 2 ζ)) (hh.comp hm) (fun ζ => hK _)
  exact this

lemma sum_abs_le (u : E d) : ∑ i, |u i| ≤ Real.sqrt d * ‖u‖ := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
  have h2 : ∑ i, u i ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp
  rw [h2] at h1
  rw [show Real.sqrt d * ‖u‖ = Real.sqrt (d * ‖u‖ ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.le_sqrt_of_sq_le h1

end A2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2

lemma phi_hasDeriv (t : ℝ) : HasDerivAt φ0 (-(t * φ0 t)) t := by
  have h := phi_deriv t 0
  -- `φ0 (t - r)` has derivative `(t - r) φ0 (t - r)` in `r`; reflect
  have h2 : HasDerivAt (fun s => φ0 s) (-(t * φ0 t)) t := by
    have hf : φ0 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := funext phi_eq
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_id t).pow 2).neg.div_const 2
      exact this.congr_deriv (by simp; ring)
    have := (h1.exp).const_mul (√(2 * Real.pi))⁻¹
    rw [hf]
    exact this.congr_deriv (by simp only []; ring)
  exact h2

lemma phi_neg (t : ℝ) : φ0 (-t) = φ0 t := by rw [phi_eq, phi_eq, neg_sq]

/-- integral against the standard normal of an indicator of `[-R, R]` -/
lemma int_Icc (f : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ t, (Icc (-R) R).indicator f t ∂gaussianReal 0 1 = ∫ t in (-R)..R, φ0 t * f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have : ∀ t, gaussianPDFReal 0 1 t * (Icc (-R) R).indicator f t
      = (Icc (-R) R).indicator (fun t => φ0 t * f t) t := by
    intro t; by_cases ht : t ∈ Icc (-R) R <;> simp [ht, φ0]
  simp_rw [this]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

/-- one–dimensional Gaussian integration by parts on `[-R, R]` -/
lemma line_ibp (u u2 : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u2 t) t) (hu2 : Continuous u2)
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ t, (Icc (-R) R).indicator (fun t => t * u t) t ∂gaussianReal 0 1 =
      ∫ t, (Icc (-R) R).indicator u2 t ∂gaussianReal 0 1 - (u R * φ0 R - u (-R) * φ0 R) := by
  rw [int_Icc _ R hR, int_Icc _ R hR]
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (u := u) (u' := u2) (v := φ0) (v' := fun t => -(t * φ0 t))
    (fun t _ => hu t) (fun t _ => phi_hasDeriv t)
    (hu2.intervalIntegrable _ _) ((continuous_id.mul phi_cont).neg.intervalIntegrable _ _)
  rw [phi_neg] at hibp
  have e1 : ∫ t in (-R)..R, φ0 t * (t * u t) = -∫ t in (-R)..R, u t * -(t * φ0 t) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
  have e2 : ∫ t in (-R)..R, φ0 t * u2 t = ∫ t in (-R)..R, u2 t * φ0 t := by
    congr 1; funext t; ring
  rw [e1, e2, hibp]; ring

/-! ### moments of the product Gaussian -/

variable {d : ℕ}

/-- Euclidean weight `P(ζ) = 1 + |ζ|` on `Fin d → ℝ` -/
noncomputable def Pw (ζ : Fin d → ℝ) : ℝ := 1 + ‖(WithLp.toLp 2 ζ : EuclideanSpace ℝ (Fin d))‖

lemma Pw_cont : Continuous (Pw (d := d)) := by
  unfold Pw; fun_prop

lemma one_le_Pw (ζ : Fin d → ℝ) : 1 ≤ Pw ζ := by unfold Pw; linarith [norm_nonneg (WithLp.toLp 2 ζ)]

lemma integrable_Pw_pow (N : ℕ) : Integrable (fun ζ => Pw ζ ^ N) (Γ d) := by
  have hm : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖) ^ N)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ N)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) (N : ℝ≥0∞)
        (ENNReal.natCast_ne_top N)).integrable_norm_pow'
      simpa using this
    refine ((h1.const_mul (2 ^ N)).add (integrable_const (2 ^ N : ℝ))).mono'
      (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases le_total ‖y‖ 1 with h | h
    · calc (1 + ‖y‖) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ 2 ^ N * ‖y‖ ^ N + 2 ^ N := by have : 0 ≤ (2:ℝ) ^ N * ‖y‖ ^ N := by positivity
                                          linarith
    · calc (1 + ‖y‖) ^ N ≤ (2 * ‖y‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖y‖ ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * ‖y‖ ^ N + 2 ^ N := by have : (0:ℝ) ≤ 2 ^ N := by positivity
                                          linarith
  rw [← map_pi_eq_stdGaussian] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).1 hg

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2

variable {d : ℕ}

def cube (R : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-R) R

lemma cube_compact (R : ℝ) : IsCompact (cube (d := d) R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma cube_meas (R : ℝ) : MeasurableSet (cube (d := d) R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma mem_cube_insertNth {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (w : Fin n → ℝ) (R : ℝ) :
    (Fin.insertNth k t w : Fin (n + 1) → ℝ) ∈ cube R ↔ t ∈ Icc (-R) R ∧ w ∈ cube R := by
  simp only [cube, Set.mem_univ_pi]
  rw [Fin.forall_iff_succAbove k]
  simp

lemma integrable_cube (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (R : ℝ) :
    Integrable ((cube R).indicator f) (Γ d) :=
  (integrable_indicator_iff (cube_meas R)).2
    (hf.continuousOn.integrableOn_compact (cube_compact R))

/-- Fubini along coordinate `k` -/
lemma integral_split {n : ℕ} (k : Fin (n + 1)) (G : (Fin (n + 1) → ℝ) → ℝ)
    (hG : Integrable G (Γ (n + 1))) :
    ∫ ζ, G ζ ∂Γ (n + 1) = ∫ w, ∫ t, G (Fin.insertNth k t w) ∂gaussianReal 0 1 ∂Γ n ∧
    Integrable (fun w => ∫ t, G (Fin.insertNth k t w) ∂gaussianReal 0 1) (Γ n) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) k).symm
  have hG' : Integrable (fun p : ℝ × (Fin n → ℝ) => G (Fin.insertNth k p.1 p.2))
      ((gaussianReal 0 1).prod (Γ n)) := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hG
    simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      using this
  refine ⟨?_, hG'.integral_prod_right⟩
  have hΓ : Γ (n + 1) = Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 := rfl
  rw [hΓ, ← hmp.integral_comp' G, ← integral_prod_symm _ hG']
  rfl

lemma insertNth_zero_add {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (w : Fin n → ℝ) :
    (Fin.insertNth k 0 w : Fin (n + 1) → ℝ) + (Pi.single k t : Fin (n + 1) → ℝ) = Fin.insertNth k t w := by
  rw [insertNth_shift, zero_add]

/-- the cube identity: Gaussian integration by parts in coordinate `k` on `[-R,R]^d` -/
lemma cube_ibp {n : ℕ} (k : Fin (n + 1)) (Dk D2k : (Fin (n + 1) → ℝ) → ℝ)
    (hDk : Continuous Dk) (hD2k : Continuous D2k)
    (hder : ∀ (ζ : Fin (n + 1) → ℝ) (t : ℝ), HasDerivAt (fun t => Dk (ζ + Pi.single k t))
      (D2k (ζ + Pi.single k t)) t)
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ ζ, (cube R).indicator (fun ζ => ζ k * Dk ζ) ζ ∂Γ (n + 1) =
      ∫ ζ, (cube R).indicator D2k ζ ∂Γ (n + 1) -
        ∫ w, (cube R).indicator (fun w => (Dk (Fin.insertNth k R w) -
          Dk (Fin.insertNth k (-R) w)) * φ0 R) w ∂Γ n := by
  have hf : Continuous fun ζ : Fin (n + 1) → ℝ => ζ k * Dk ζ := (continuous_apply k).mul hDk
  obtain ⟨eA, -⟩ := integral_split k _ (integrable_cube _ hf R)
  obtain ⟨eB, iB⟩ := integral_split k _ (integrable_cube _ hD2k R)
  have hbc : Continuous fun w : Fin n → ℝ =>
      (Dk (Fin.insertNth k R w) - Dk (Fin.insertNth k (-R) w)) * φ0 R := by
    have h1 : Continuous fun w : Fin n → ℝ => (Fin.insertNth k R w : Fin (n + 1) → ℝ) :=
      Continuous.finInsertNth k continuous_const continuous_id
    have h2 : Continuous fun w : Fin n → ℝ => (Fin.insertNth k (-R) w : Fin (n + 1) → ℝ) :=
      Continuous.finInsertNth k continuous_const continuous_id
    exact ((hDk.comp h1).sub (hDk.comp h2)).mul continuous_const
  have iC := integrable_cube (d := n) _ hbc R
  rw [eA, eB, ← integral_sub iB iC]
  congr 1; funext w
  by_cases hw : w ∈ cube R
  · have e1 : (fun t => (cube R).indicator (fun ζ : Fin (n + 1) → ℝ => ζ k * Dk ζ)
        (Fin.insertNth k t w)) =
        (Icc (-R) R).indicator (fun t => t * Dk (Fin.insertNth k t w)) := by
      funext t
      by_cases ht : t ∈ Icc (-R) R
      · rw [indicator_of_mem ((mem_cube_insertNth k t w R).2 ⟨ht, hw⟩), indicator_of_mem ht,
          Fin.insertNth_apply_same]
      · rw [indicator_of_notMem (fun h => ht ((mem_cube_insertNth k t w R).1 h).1),
          indicator_of_notMem ht]
    have e2 : (fun t => (cube R).indicator D2k (Fin.insertNth k t w)) =
        (Icc (-R) R).indicator (fun t => D2k (Fin.insertNth k t w)) := by
      funext t
      by_cases ht : t ∈ Icc (-R) R
      · rw [indicator_of_mem ((mem_cube_insertNth k t w R).2 ⟨ht, hw⟩), indicator_of_mem ht]
      · rw [indicator_of_notMem (fun h => ht ((mem_cube_insertNth k t w R).1 h).1),
          indicator_of_notMem ht]
    rw [e1, e2, indicator_of_mem hw]
    have hu : ∀ t, HasDerivAt (fun t => Dk (Fin.insertNth k t w))
        (D2k (Fin.insertNth k t w)) t := by
      intro t
      have := hder (Fin.insertNth k 0 w) t
      simp only [insertNth_zero_add] at this
      exact this
    have hu2 : Continuous fun t => D2k (Fin.insertNth k t w) :=
      hD2k.comp (Continuous.finInsertNth k continuous_id continuous_const)
    rw [line_ibp _ _ hu hu2 R hR]
    ring
  · have e1 : ∀ t, (Fin.insertNth k t w : Fin (n + 1) → ℝ) ∉ cube R :=
      fun t h => hw ((mem_cube_insertNth k t w R).1 h).2
    simp [indicator_of_notMem (e1 _), indicator_of_notMem hw]

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2

variable {d : ℕ}

lemma coord_le_norm (ζ : Fin d → ℝ) (k : Fin d) :
    |ζ k| ≤ ‖(WithLp.toLp 2 ζ : EuclideanSpace ℝ (Fin d))‖ := by
  have := PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 ζ) k
  simpa using this

lemma coord_le_Pw (ζ : Fin d → ℝ) (k : Fin d) : |ζ k| ≤ Pw ζ := by
  have := coord_le_norm ζ k; unfold Pw; linarith

lemma norm_le_of_cube (ζ : Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, |ζ i| ≤ R) :
    ‖(WithLp.toLp 2 ζ : EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt d * R := by
  rw [EuclideanSpace.norm_eq]
  rw [show Real.sqrt d * R = Real.sqrt (d * R ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(WithLp.toLp 2 ζ : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        have := h i
        nlinarith [abs_nonneg (ζ i), sq_abs (ζ i)]
    _ = d * R ^ 2 := by simp

/-- per-coordinate identity with an explicit bound on the boundary term -/
lemma cube_ibp' (k : Fin d) (Dk D2k : (Fin d → ℝ) → ℝ)
    (hDk : Continuous Dk) (hD2k : Continuous D2k)
    (hder : ∀ (ζ : Fin d → ℝ) (t : ℝ), HasDerivAt (fun t => Dk (ζ + Pi.single k t))
      (D2k (ζ + Pi.single k t)) t)
    (C : ℝ) (N : ℕ) (hb : ∀ ζ, |Dk ζ| ≤ C * Pw ζ ^ N) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b : ℝ, |b| ≤ 2 * C * (1 + Real.sqrt d * R) ^ N * φ0 R ∧
      ∫ ζ, (cube R).indicator (fun ζ => ζ k * Dk ζ) ζ ∂Γ d =
        ∫ ζ, (cube R).indicator D2k ζ ∂Γ d - b := by
  cases d with
  | zero => exact k.elim0
  | succ n =>
  refine ⟨_, ?_, cube_ibp k Dk D2k hDk hD2k hder R hR⟩
  have hφ := phi_nonneg R
  have key : ∀ w : Fin n → ℝ, ‖(cube R).indicator (fun w => (Dk (Fin.insertNth k R w) -
      Dk (Fin.insertNth k (-R) w)) * φ0 R) w‖ ≤ 2 * C * (1 + Real.sqrt (n + 1 : ℕ) * R) ^ N * φ0 R := by
    intro w
    have hface : ∀ s : ℝ, |s| ≤ R → w ∈ cube R →
        |Dk (Fin.insertNth k s w)| ≤ C * (1 + Real.sqrt (n + 1 : ℕ) * R) ^ N := by
      intro s hs hw
      refine (hb _).trans ?_
      have hC : 0 ≤ C := by
        have := (abs_nonneg _).trans (hb 0)
        have h1 : 0 < Pw (0 : Fin (n + 1) → ℝ) ^ N := pow_pos (by linarith [one_le_Pw (d := n + 1) 0]) N
        exact nonneg_of_mul_nonneg_left this h1
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀ (by linarith [one_le_Pw (Fin.insertNth k s w)])
      unfold Pw
      have : ∀ i, |(Fin.insertNth k s w : Fin (n + 1) → ℝ) i| ≤ R := by
        intro i
        rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
        · simpa using hs
        · simp only [Fin.insertNth_apply_succAbove]
          have := (Set.mem_univ_pi.1 hw) j
          exact abs_le.2 ⟨this.1, this.2⟩
      linarith [norm_le_of_cube _ R hR this]
    by_cases hw : w ∈ cube R
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ]
      have h1 := hface R (by rw [abs_of_nonneg hR]) hw
      have h2 := hface (-R) (by rw [abs_neg, abs_of_nonneg hR]) hw
      have := abs_sub (Dk (Fin.insertNth k R w)) (Dk (Fin.insertNth k (-R) w))
      nlinarith
    · rw [indicator_of_notMem hw, norm_zero]
      have hC : 0 ≤ C := by
        have := (abs_nonneg _).trans (hb 0)
        have h1 : 0 < Pw (0 : Fin (n + 1) → ℝ) ^ N := pow_pos (by linarith [one_le_Pw (d := n + 1) 0]) N
        exact nonneg_of_mul_nonneg_left this h1
      have : 0 ≤ 1 + Real.sqrt (n + 1 : ℕ) * R := by positivity
      positivity
  have := norm_integral_le_of_norm_le_const (μ := Γ n) (ae_of_all _ key)
  simpa using this

/-- polynomial times Gaussian density tends to zero -/
lemma poly_phi_tendsto (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    Tendsto (fun R => (1 + a * R) ^ N * φ0 R) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => ((1 + a) ^ N * Real.exp (1 / 2) * (√(2 * Real.pi))⁻¹)
      * (R ^ N * Real.exp (-R))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul
      ((1 + a) ^ N * Real.exp (1 / 2) * (√(2 * Real.pi))⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    have := phi_nonneg R
    positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    rw [phi_eq]
    have h1 : (1 + a * R) ^ N ≤ (1 + a) ^ N * R ^ N := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); nlinarith
    have h2 : Real.exp (-(R ^ 2) / 2) ≤ Real.exp (1 / 2) * Real.exp (-R) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg (R - 1)]
    have h3 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
    calc (1 + a * R) ^ N * ((√(2 * Real.pi))⁻¹ * Real.exp (-(R ^ 2) / 2))
        ≤ ((1 + a) ^ N * R ^ N) * ((√(2 * Real.pi))⁻¹ * (Real.exp (1 / 2) * Real.exp (-R))) := by
          gcongr
      _ = _ := by ring

/-- cube integrals converge to the full integral -/
lemma tendsto_cube (f : (Fin d → ℝ) → ℝ) (hf : Integrable f (Γ d)) :
    Tendsto (fun R => ∫ ζ, (cube R).indicator f ζ ∂Γ d) atTop (𝓝 (∫ ζ, f ζ ∂Γ d)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ‖f ζ‖)
    (Eventually.of_forall fun R => (hf.indicator (cube_meas R)).aestronglyMeasurable)
    (Eventually.of_forall fun R => ae_of_all _ fun ζ => norm_indicator_le_norm_self _ _)
    hf.norm (ae_of_all _ fun ζ => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (∑ i, |ζ i|)] with R hR
  have hmem : ζ ∈ cube R := by
    refine Set.mem_univ_pi.2 fun i => ?_
    have : |ζ i| ≤ ∑ j, |ζ j| :=
      Finset.single_le_sum (f := fun j => |ζ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact abs_le.1 (this.trans hR)
  rw [indicator_of_mem hmem]

/-- **Gaussian Stein inequality.** If `Dₖ` are the partial derivatives of some function along the
coordinate lines, with line derivatives `D2ₖ`, and `∑ₖ D2ₖ ≤ U`, then
`∑ₖ E[ξₖ Dₖ(ξ)] ≤ E[U(ξ)]` for a standard Gaussian `ξ`. -/
theorem stein_ineq (D D2 : Fin d → (Fin d → ℝ) → ℝ) (U : (Fin d → ℝ) → ℝ)
    (hD : ∀ k, Continuous (D k)) (hD2 : ∀ k, Continuous (D2 k))
    (C : ℝ) (N : ℕ) (hDb : ∀ k ζ, |D k ζ| ≤ C * Pw ζ ^ N) (hUi : Integrable U (Γ d))
    (hder : ∀ k (ζ : Fin d → ℝ) (t : ℝ), HasDerivAt (fun t => D k (ζ + Pi.single k t))
      (D2 k (ζ + Pi.single k t)) t)
    (hle : ∀ ζ, ∑ k, D2 k ζ ≤ U ζ) :
    ∑ k, ∫ ζ, ζ k * D k ζ ∂Γ d ≤ ∫ ζ, U ζ ∂Γ d := by
  -- integrability of `ζₖ Dₖ(ζ)`
  have hint : ∀ k, Integrable (fun ζ => ζ k * D k ζ) (Γ d) := by
    intro k
    refine ((integrable_Pw_pow (N + 1)).const_mul C).mono'
      ((continuous_apply k).mul (hD k)).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_succ]
    have h1 := coord_le_Pw ζ k
    have h2 := hDb k ζ
    have h3 : 0 ≤ Pw ζ := by linarith [one_le_Pw ζ]
    calc |ζ k| * |D k ζ| ≤ Pw ζ * (C * Pw ζ ^ N) :=
          mul_le_mul h1 h2 (abs_nonneg _) h3
      _ = C * (Pw ζ ^ N * Pw ζ) := by ring
  -- the cube inequality
  have hcube : ∀ R : ℝ, 0 ≤ R → ∑ k, ∫ ζ, (cube R).indicator (fun ζ => ζ k * D k ζ) ζ ∂Γ d ≤
      ∫ ζ, (cube R).indicator U ζ ∂Γ d + d * (2 * C * (1 + Real.sqrt d * R) ^ N * φ0 R) := by
    intro R hR
    choose b hb heq using fun k => cube_ibp' k (D k) (D2 k) (hD k) (hD2 k) (hder k) C N (hDb k) R hR
    simp_rw [heq]
    rw [Finset.sum_sub_distrib]
    have hsum : ∑ k, ∫ ζ, (cube R).indicator (D2 k) ζ ∂Γ d =
        ∫ ζ, (cube R).indicator (fun ζ => ∑ k, D2 k ζ) ζ ∂Γ d := by
      rw [← integral_finsetSum _ fun k _ => integrable_cube _ (hD2 k) R]
      congr 1; funext ζ
      by_cases hz : ζ ∈ cube R <;> simp [hz]
    have hmono : ∫ ζ, (cube R).indicator (fun ζ => ∑ k, D2 k ζ) ζ ∂Γ d ≤
        ∫ ζ, (cube R).indicator U ζ ∂Γ d :=
      integral_mono (integrable_cube _ (continuous_finsetSum _ fun k _ => hD2 k) R)
        (hUi.indicator (cube_meas R)) (fun ζ => indicator_le_indicator (hle ζ))
    have hbsum : -∑ k, b k ≤ d * (2 * C * (1 + Real.sqrt d * R) ^ N * φ0 R) := by
      have : ∀ k ∈ Finset.univ, -b k ≤ 2 * C * (1 + Real.sqrt d * R) ^ N * φ0 R :=
        fun k _ => (neg_le_abs _).trans (hb k)
      have := Finset.sum_le_sum this
      simpa [Finset.sum_neg_distrib] using this
    linarith
  -- limits
  have hL : Tendsto (fun R => ∑ k, ∫ ζ, (cube R).indicator (fun ζ => ζ k * D k ζ) ζ ∂Γ d) atTop
      (𝓝 (∑ k, ∫ ζ, ζ k * D k ζ ∂Γ d)) :=
    tendsto_finsetSum _ fun k _ => tendsto_cube _ (hint k)
  have hR' : Tendsto (fun R => ∫ ζ, (cube R).indicator U ζ ∂Γ d +
      d * (2 * C * (1 + Real.sqrt d * R) ^ N * φ0 R)) atTop (𝓝 (∫ ζ, U ζ ∂Γ d + d * (2 * C * 0))) := by
    refine (tendsto_cube U hUi).add (Tendsto.const_mul _ ?_)
    have := (poly_phi_tendsto (Real.sqrt d) (Real.sqrt_nonneg _) N).const_mul (2 * C)
    simpa [mul_assoc] using this
  simp only [mul_zero, add_zero] at hR'
  exact le_of_tendsto_of_tendsto hL hR' ((eventually_ge_atTop 0).mono hcube)

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

noncomputable abbrev eb (k : Fin d) : E d := EuclideanSpace.single k (1 : ℝ)

lemma toLp_eq_sum (ζ : Fin d → ℝ) : (WithLp.toLp 2 ζ : E d) = ∑ k, ζ k • eb k := by
  ext i
  simp [eb, Pi.single_apply]

lemma toLp_add_single (ζ : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    (WithLp.toLp 2 (ζ + Pi.single k t) : E d) = WithLp.toLp 2 ζ + t • eb k := by
  ext i
  simp [eb, PiLp.single_apply, Pi.single_apply]

lemma mv_eb (σ : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) : mv σ (eb k) = ∑ i, σ i k • eb i := by
  ext i
  simp [mv, eb, Matrix.mulVec, dotProduct, PiLp.single_apply, Pi.single_apply]

lemma mv_add (σ : Matrix (Fin d) (Fin d) ℝ) (v w : E d) : mv σ (v + w) = mv σ v + mv σ w := by
  simp only [mv_clm, map_add]

lemma mv_smul (σ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (v : E d) : mv σ (c • v) = c • mv σ v := by
  simp only [mv_clm, map_smul]

/-- `∑ₖ B(σeₖ, σeₖ) = ∑ᵢⱼ (σσ')ᵢⱼ B(eᵢ, eⱼ)` -/
lemma trace_identity (B : E d →L[ℝ] E d →L[ℝ] ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) :
    ∑ k, B (mv σ (eb k)) (mv σ (eb k)) = ∑ i, ∑ j, (σ * σᵀ) i j * B (eb i) (eb j) := by
  have h1 : ∀ k, B (mv σ (eb k)) (mv σ (eb k)) = ∑ i, ∑ j, σ i k * σ j k * B (eb i) (eb j) := by
    intro k
    simp only [mv_eb, map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h1, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- `∑ₖ ζₖ L(σeₖ) = L(σζ)` -/
lemma sum_coord (L : E d →L[ℝ] ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) (ζ : Fin d → ℝ) :
    ∑ k, ζ k * L (mv σ (eb k)) = L (mv σ (WithLp.toLp 2 ζ)) := by
  rw [toLp_eq_sum]
  simp only [mv_clm, map_sum, map_smul, smul_eq_mul]

/-- `⟪∇F(y), v⟫ = DF(y) v` -/
lemma inner_gradient (F : E d → ℝ) (y v : E d) :
    inner ℝ (gradient F y) v = fderiv ℝ F y v := by
  simp [gradient]

lemma norm_gradient (F : E d → ℝ) (y : E d) : ‖gradient F y‖ = ‖fderiv ℝ F y‖ := by
  simp [gradient]

lemma partial2_eq (F : E d → ℝ) (hF : ContDiff ℝ 2 F) (i j : Fin d) (y : E d) :
    partial2 F i j y = fderiv ℝ (fderiv ℝ F) y (eb i) (eb j) := by
  unfold partial2
  rw [iteratedFDeriv_two_apply]
  rfl

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

noncomputable abbrev ML (σ : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) σ

lemma norm_mv (σ : Matrix (Fin d) (Fin d) ℝ) (v : E d) : ‖mv σ v‖ ≤ ‖ML σ‖ * ‖v‖ := by
  rw [mv_clm]; exact (ML σ).le_opNorm v

/-- the frozen Gaussian point `x + s g + √s σ ζ` -/
noncomputable def Zf (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (ζ : Fin d → ℝ) : E d :=
  x + s • gx + Real.sqrt s • mv σ (WithLp.toLp 2 ζ)

lemma Zf_cont (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) : Continuous (Zf x gx σ s) := by
  have : Continuous fun ζ : Fin d → ℝ => mv σ (WithLp.toLp 2 ζ) := by
    simp_rw [mv_clm]; exact (ML σ).continuous.comp (PiLp.continuous_toLp 2 _)
  unfold Zf; fun_prop

lemma Zf_add_single (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (ζ : Fin d → ℝ)
    (k : Fin d) (t : ℝ) :
    Zf x gx σ s (ζ + Pi.single k t) = Zf x gx σ s ζ + t • (Real.sqrt s • mv σ (eb k)) := by
  simp only [Zf, toLp_add_single, mv_add, mv_smul, smul_add, smul_smul]
  rw [mul_comm t]; abel

lemma Zf_bound (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s S : ℝ) (hs : 0 ≤ s) (hsS : s ≤ S)
    (ζ : Fin d → ℝ) :
    1 + ‖Zf x gx σ s ζ‖ ≤ (1 + ‖x‖ + S * ‖gx‖ + Real.sqrt S * ‖ML σ‖) * Pw ζ := by
  have h1 : ‖Zf x gx σ s ζ‖ ≤ ‖x‖ + S * ‖gx‖ + Real.sqrt S * (‖ML σ‖ * ‖(WithLp.toLp 2 ζ : E d)‖) := by
    unfold Zf
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right hsS (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt hsS) (norm_mv _ _) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hS : 0 ≤ S := hs.trans hsS
  have hv := norm_nonneg (WithLp.toLp 2 ζ : E d)
  have h2 : 0 ≤ Real.sqrt S * ‖ML σ‖ := by positivity
  have h3 : 0 ≤ S * ‖gx‖ := by positivity
  unfold Pw
  nlinarith [norm_nonneg x]

/-! ### derivative in time -/

section deriv

variable (F : E d → ℝ) (hF : ContDiff ℝ 2 F) (K : ℝ) (N : ℕ)
  (hFb : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ (N + 1)) (hF'b : ∀ y, ‖fderiv ℝ F y‖ ≤ K * (1 + ‖y‖) ^ N)
  (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ)

include hF in
lemma F_diff : Differentiable ℝ F := hF.differentiable (by norm_num)

include hF in
lemma F'_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)

include hF in
lemma F''_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
  (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

include hF in
lemma F'_diff : Differentiable ℝ (fderiv ℝ F) :=
  (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

include hF in
/-- time derivative of `F(Z_s ζ)` -/
lemma hasDeriv_time (s : ℝ) (hs : 0 < s) (ζ : Fin d → ℝ) :
    HasDerivAt (fun s => F (Zf x gx σ s ζ))
      (fderiv ℝ F (Zf x gx σ s ζ) (gx + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ))) s := by
  have h1 : HasDerivAt (fun s => Zf x gx σ s ζ) (gx + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ)) s := by
    have hsq := Real.hasDerivAt_sqrt hs.ne'
    have h2 := ((hasDerivAt_id s).smul_const gx).const_add x
    have h3 := hsq.smul_const (mv σ (WithLp.toLp 2 ζ))
    have h4 : HasDerivAt (fun s => Zf x gx σ s ζ)
        ((1 : ℝ) • gx + (1 / (2 * Real.sqrt s)) • mv σ (WithLp.toLp 2 ζ)) s := h2.add h3
    exact h4.congr_deriv (by simp only [one_smul, one_div])
  exact ((F_diff F hF) _).hasFDerivAt.comp_hasDerivAt s h1

end deriv

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

lemma int_of_bound (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (c : ℝ) (M : ℕ)
    (h : ∀ ζ, |f ζ| ≤ c * Pw ζ ^ M) : Integrable f (Γ d) :=
  ((integrable_Pw_pow M).const_mul c).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ζ => by rw [Real.norm_eq_abs]; exact h ζ)

lemma Pw_pos (ζ : Fin d → ℝ) : 0 < Pw ζ := lt_of_lt_of_le one_pos (one_le_Pw ζ)

lemma Pw_pow_mono (ζ : Fin d → ℝ) {m n : ℕ} (h : m ≤ n) : Pw ζ ^ m ≤ Pw ζ ^ n :=
  pow_le_pow_right₀ (one_le_Pw ζ) h

lemma norm_eb (k : Fin d) : ‖eb k‖ = 1 := by simp [eb]

section dynkin

variable (F : E d → ℝ) (hF : ContDiff ℝ 2 F) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
  (hFb : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ (N + 1)) (hF'b : ∀ y, ‖fderiv ℝ F y‖ ≤ K * (1 + ‖y‖) ^ N)
  (g : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
  (σ : Matrix (Fin d) (Fin d) ℝ) (c₁ cℓ : ℝ)
  (hgen : ∀ y, fderiv ℝ F y (g y) + (1 / 2) * ∑ i, ∑ j, (σ * σᵀ) i j *
      fderiv ℝ (fderiv ℝ F) y (eb i) (eb j) ≤ -c₁ * F y + cℓ)
  (x : E d)

include hg hL in
lemma g_cont : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun y z => by
    rw [dist_eq_norm, dist_eq_norm]; exact hg y z).continuous

include hg hL in
lemma g_bound (y : E d) : ‖g y‖ ≤ (‖g 0‖ + L) * (1 + ‖y‖) := by
  have := hg y 0
  rw [sub_zero] at this
  have h1 : ‖g y‖ ≤ ‖g 0‖ + L * ‖y‖ := by
    have := norm_sub_norm_le (g y) (g 0); linarith
  nlinarith [norm_nonneg y, norm_nonneg (g 0)]

/-- the growth constant of `Z_s` for `s ≤ S` -/
noncomputable def aC (S : ℝ) : ℝ := 1 + ‖x‖ + S * ‖g x‖ + Real.sqrt S * ‖ML σ‖

lemma aC_pos (S : ℝ) (hS : 0 ≤ S) : 0 < aC g σ x S := by
  unfold aC; positivity

include hFb hK in
lemma F_Z_bound (s S : ℝ) (hs : 0 ≤ s) (hsS : s ≤ S) (ζ : Fin d → ℝ) :
    |F (Zf x (g x) σ s ζ)| ≤ (K * aC g σ x S ^ (N + 1)) * Pw ζ ^ (N + 1) := by
  refine (hFb _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Zf_bound x (g x) σ s S hs hsS ζ) _) hK

include hF'b hK in
lemma F'_Z_bound (s S : ℝ) (hs : 0 ≤ s) (hsS : s ≤ S) (ζ : Fin d → ℝ) :
    ‖fderiv ℝ F (Zf x (g x) σ s ζ)‖ ≤ (K * aC g σ x S ^ N) * Pw ζ ^ N := by
  refine (hF'b _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Zf_bound x (g x) σ s S hs hsS ζ) _) hK

include hF hK hFb hF'b hg hL hgen in
/-- **Dynkin inequality for the frozen Gaussian.** -/
lemma deriv_le (s : ℝ) (hs : 0 < s) :
    ∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ)) ∂Γ d ≤
      -c₁ * ∫ ζ, F (Zf x (g x) σ s ζ) ∂Γ d + cℓ +
        ∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x - g (Zf x (g x) σ s ζ)) ∂Γ d := by
  set Z := Zf x (g x) σ s
  have hZc : Continuous Z := Zf_cont _ _ _ _
  have hgc := g_cont g L hL hg
  set a := aC g σ x s
  have ha : 0 < a := aC_pos g σ x s hs.le
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hσ := norm_nonneg (ML σ)
  have hLc : Continuous fun ζ => fderiv ℝ F (Z ζ) := (F'_cont F hF).comp hZc
  have hKa : ∀ ζ : Fin d → ℝ, 0 ≤ K * a ^ N * Pw ζ ^ N := fun ζ =>
    mul_nonneg (mul_nonneg hK (pow_nonneg ha.le N)) (pow_nonneg (Pw_pos ζ).le N)
  -- integrable pieces
  have hb1 := F_Z_bound F K hK N hFb g σ x s s hs.le le_rfl
  have hb2 := F'_Z_bound F K hK N hF'b g σ x s s hs.le le_rfl
  have hZb := fun ζ => Zf_bound x (g x) σ s s hs.le le_rfl ζ
  have i3 : Integrable (fun ζ => F (Z ζ)) (Γ d) :=
    int_of_bound _ ((F_diff F hF).continuous.comp hZc) _ _ hb1
  have i1 : Integrable (fun ζ => fderiv ℝ F (Z ζ) (g x)) (Γ d) := by
    refine int_of_bound _ (hLc.clm_apply continuous_const) (K * a ^ N * ‖g x‖) N fun ζ => ?_
    refine ((fderiv ℝ F (Z ζ)).le_opNorm _).trans ?_
    have := hb2 ζ
    calc ‖fderiv ℝ F (Z ζ)‖ * ‖g x‖ ≤ (K * a ^ N * Pw ζ ^ N) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  have i5 : Integrable (fun ζ => fderiv ℝ F (Z ζ) (g (Z ζ))) (Γ d) := by
    refine int_of_bound _ (hLc.clm_apply (hgc.comp hZc)) (K * a ^ N * ((‖g 0‖ + L) * a)) (N + 1)
      fun ζ => ?_
    refine ((fderiv ℝ F (Z ζ)).le_opNorm _).trans ?_
    have h1 := hb2 ζ
    have h2 : ‖g (Z ζ)‖ ≤ (‖g 0‖ + L) * a * Pw ζ := by
      refine (g_bound g L hL hg _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hZb ζ) (by positivity)
    calc ‖fderiv ℝ F (Z ζ)‖ * ‖g (Z ζ)‖ ≤ (K * a ^ N * Pw ζ ^ N) * ((‖g 0‖ + L) * a * Pw ζ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (hKa ζ)
      _ = _ := by rw [pow_succ]; ring
  have i2 : Integrable (fun ζ => fderiv ℝ F (Z ζ) (mv σ (WithLp.toLp 2 ζ))) (Γ d) := by
    have hvc : Continuous fun ζ : Fin d → ℝ => mv σ (WithLp.toLp 2 ζ) := by
      simp_rw [mv_clm]; exact (ML σ).continuous.comp (PiLp.continuous_toLp 2 _)
    refine int_of_bound _ (hLc.clm_apply hvc) (K * a ^ N * ‖ML σ‖) (N + 1) fun ζ => ?_
    refine ((fderiv ℝ F (Z ζ)).le_opNorm _).trans ?_
    have h1 := hb2 ζ
    have h2 : ‖mv σ (WithLp.toLp 2 ζ)‖ ≤ ‖ML σ‖ * Pw ζ := by
      refine (norm_mv _ _).trans (mul_le_mul_of_nonneg_left ?_ hσ)
      unfold Pw; linarith
    calc ‖fderiv ℝ F (Z ζ)‖ * ‖mv σ (WithLp.toLp 2 ζ)‖ ≤ (K * a ^ N * Pw ζ ^ N) * (‖ML σ‖ * Pw ζ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (hKa ζ)
      _ = _ := by rw [pow_succ]; ring
  -- Stein
  set w : Fin d → E d := fun k => Real.sqrt s • mv σ (eb k)
  set D : Fin d → (Fin d → ℝ) → ℝ := fun k ζ => fderiv ℝ F (Z ζ) (w k)
  set D2 : Fin d → (Fin d → ℝ) → ℝ := fun k ζ => fderiv ℝ (fderiv ℝ F) (Z ζ) (w k) (w k)
  set U : (Fin d → ℝ) → ℝ := fun ζ =>
    2 * s * (-c₁ * F (Z ζ) + cℓ - fderiv ℝ F (Z ζ) (g (Z ζ)))
  have hUi : Integrable U (Γ d) :=
    (((i3.const_mul (-c₁)).add (integrable_const cℓ)).sub i5).const_mul (2 * s)
  have hw : ∀ k, ‖w k‖ ≤ Real.sqrt s * ‖ML σ‖ := by
    intro k
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
    have := norm_mv σ (eb k); rw [norm_eb, mul_one] at this
    exact mul_le_mul_of_nonneg_left this hsq.le
  have hstein := stein_ineq D D2 U
    (fun k => hLc.clm_apply continuous_const)
    (fun k => (((F''_cont F hF).comp hZc).clm_apply continuous_const).clm_apply continuous_const)
    (K * a ^ N * (Real.sqrt s * ‖ML σ‖)) N
    (fun k ζ => by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ F (Z ζ)).le_opNorm _).trans ?_
      calc ‖fderiv ℝ F (Z ζ)‖ * ‖w k‖ ≤ (K * a ^ N * Pw ζ ^ N) * (Real.sqrt s * ‖ML σ‖) :=
            mul_le_mul (hb2 ζ) (hw k) (norm_nonneg _) (hKa ζ)
        _ = _ := by ring)
    hUi
    (fun k ζ t => by
      have hy : HasDerivAt (fun t : ℝ => Z ζ + t • w k) (w k) t := by
        simpa using ((hasDerivAt_id t).smul_const (w k)).const_add (Z ζ)
      have h1 := ((F'_diff F hF) (Z ζ + t • w k)).hasFDerivAt.comp_hasDerivAt t hy
      have h2 := h1.clm_apply (hasDerivAt_const t (w k))
      simp only [map_zero, add_zero] at h2
      have e : ∀ t', Z (ζ + Pi.single k t') = Z ζ + t' • w k := fun t' => Zf_add_single _ _ _ _ _ _ _
      simp only [D, D2, e]
      exact h2)
    (fun ζ => by
      have e1 : ∑ k, D2 k ζ = s * ∑ k, fderiv ℝ (fderiv ℝ F) (Z ζ) (mv σ (eb k)) (mv σ (eb k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [D2, w, map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, Real.mul_self_sqrt hs.le]
      rw [e1, trace_identity]
      have := hgen (Z ζ)
      simp only [U]
      nlinarith)
  -- rewrite the Stein left-hand side
  have hint : ∀ k, Integrable (fun ζ => ζ k * D k ζ) (Γ d) := by
    intro k
    refine int_of_bound _ ((continuous_apply k).mul (hLc.clm_apply continuous_const))
      (K * a ^ N * (Real.sqrt s * ‖ML σ‖)) (N + 1) fun ζ => ?_
    rw [abs_mul, pow_succ]
    have h1 := coord_le_Pw ζ k
    have h2 : |D k ζ| ≤ K * a ^ N * Pw ζ ^ N * (Real.sqrt s * ‖ML σ‖) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ F (Z ζ)).le_opNorm _).trans ?_
      exact mul_le_mul (hb2 ζ) (hw k) (norm_nonneg _) (hKa ζ)
    have := Pw_pos ζ
    calc |ζ k| * |D k ζ| ≤ Pw ζ * (K * a ^ N * Pw ζ ^ N * (Real.sqrt s * ‖ML σ‖)) :=
          mul_le_mul h1 h2 (abs_nonneg _) this.le
      _ = _ := by ring
  have hlhs : ∑ k, ∫ ζ, ζ k * D k ζ ∂Γ d =
      Real.sqrt s * ∫ ζ, fderiv ℝ F (Z ζ) (mv σ (WithLp.toLp 2 ζ)) ∂Γ d := by
    rw [← integral_finsetSum _ fun k _ => hint k, ← integral_const_mul]
    congr 1; funext ζ
    have := sum_coord (fderiv ℝ F (Z ζ)) σ ζ
    simp only [D, w, map_smul, smul_eq_mul]
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hrhs : ∫ ζ, U ζ ∂Γ d = 2 * s * (-c₁ * ∫ ζ, F (Z ζ) ∂Γ d + cℓ -
      ∫ ζ, fderiv ℝ F (Z ζ) (g (Z ζ)) ∂Γ d) := by
    have i6 : Integrable (fun ζ => -c₁ * F (Z ζ) + cℓ) (Γ d) :=
      (i3.const_mul _).add (integrable_const _)
    have i7 : Integrable (fun ζ => -c₁ * F (Z ζ)) (Γ d) := i3.const_mul _
    simp only [U]
    rw [integral_const_mul, integral_sub i6 i5, integral_add i7 (integrable_const _),
      integral_const_mul, integral_const]
    simp
  rw [hlhs, hrhs] at hstein
  -- assemble
  have hsplit : ∀ ζ, fderiv ℝ F (Z ζ) (g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ)) =
      fderiv ℝ F (Z ζ) (g x) + (2 * Real.sqrt s)⁻¹ * fderiv ℝ F (Z ζ) (mv σ (WithLp.toLp 2 ζ)) := by
    intro ζ; rw [map_add, map_smul, smul_eq_mul]
  have hsplit2 : ∀ ζ, fderiv ℝ F (Z ζ) (g x - g (Z ζ)) =
      fderiv ℝ F (Z ζ) (g x) - fderiv ℝ F (Z ζ) (g (Z ζ)) := fun ζ => map_sub _ _ _
  simp_rw [hsplit, hsplit2]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, integral_sub i1 i5]
  set I2 := ∫ ζ, fderiv ℝ F (Z ζ) (mv σ (WithLp.toLp 2 ζ)) ∂Γ d
  set R := -c₁ * ∫ ζ, F (Z ζ) ∂Γ d + cℓ - ∫ ζ, fderiv ℝ F (Z ζ) (g (Z ζ)) ∂Γ d
  have key : (2 * Real.sqrt s)⁻¹ * I2 ≤ R := by
    have h2s : 0 < 2 * Real.sqrt s := by positivity
    rw [inv_mul_le_iff₀ h2s]
    have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    have : Real.sqrt s * (Real.sqrt s * I2) ≤ Real.sqrt s * (2 * s * R) :=
      mul_le_mul_of_nonneg_left hstein hsq.le
    rw [← mul_assoc, hss] at this
    nlinarith
  linarith

end dynkin

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

lemma Zf_cont_time (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (ζ : Fin d → ℝ) :
    Continuous fun s => Zf x gx σ s ζ := by
  unfold Zf; fun_prop

lemma Zf_zero (x gx : E d) (σ : Matrix (Fin d) (Fin d) ℝ) (ζ : Fin d → ℝ) :
    Zf x gx σ 0 ζ = x := by simp [Zf]

section gron

variable (F : E d → ℝ) (hF : ContDiff ℝ 2 F) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
  (hFb : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ (N + 1)) (hF'b : ∀ y, ‖fderiv ℝ F y‖ ≤ K * (1 + ‖y‖) ^ N)
  (g : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
  (σ : Matrix (Fin d) (Fin d) ℝ) (c₁ cℓ : ℝ)
  (hgen : ∀ y, fderiv ℝ F y (g y) + (1 / 2) * ∑ i, ∑ j, (σ * σᵀ) i j *
      fderiv ℝ (fderiv ℝ F) y (eb i) (eb j) ≤ -c₁ * F y + cℓ)
  (x : E d)

include hF hK hFb hF'b in
lemma u_hasDeriv (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s => ∫ ζ, F (Zf x (g x) σ s ζ) ∂Γ d)
      (∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ))
        ∂Γ d) s := by
  set a := aC g σ x (2 * s)
  have ha : 0 < a := aC_pos g σ x (2 * s) (by linarith)
  set c0 := (2 * Real.sqrt (s / 2))⁻¹
  have hc0 : 0 < c0 := by positivity
  set B : (Fin d → ℝ) → ℝ := fun ζ => (K * a ^ N * (‖g x‖ + c0 * ‖ML σ‖)) * Pw ζ ^ (N + 1)
  have hball : Metric.ball s (s / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (by linarith)
  have hmem : ∀ s' ∈ Metric.ball s (s / 2), s / 2 < s' ∧ s' < 2 * s := by
    intro s' hs'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
    constructor <;> linarith [hs'.1, hs'.2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := B)
    (F := fun s' ζ => F (Zf x (g x) σ s' ζ))
    (F' := fun s' ζ => fderiv ℝ F (Zf x (g x) σ s' ζ)
      (g x + (2 * Real.sqrt s')⁻¹ • mv σ (WithLp.toLp 2 ζ))) hball
    (Eventually.of_forall fun s' =>
      ((F_diff F hF).continuous.comp (Zf_cont x (g x) σ s')).aestronglyMeasurable)
    (int_of_bound _ ((F_diff F hF).continuous.comp (Zf_cont x (g x) σ s)) _ _
      (F_Z_bound F K hK N hFb g σ x s s hs.le le_rfl))
    ?_ ?_ ?_ ?_).2
  · have hvc : Continuous fun ζ : Fin d → ℝ => mv σ (WithLp.toLp 2 ζ) := by
      simp_rw [mv_clm]; exact (ML σ).continuous.comp (PiLp.continuous_toLp 2 _)
    have hL1 : Continuous fun ζ => fderiv ℝ F (Zf x (g x) σ s ζ) :=
      (F'_cont F hF).comp (Zf_cont x (g x) σ s)
    have hv1 : Continuous fun ζ : Fin d → ℝ => g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ) :=
      continuous_const.add (continuous_smul.comp (continuous_const.prodMk hvc))
    have hcont : Continuous fun ζ => fderiv ℝ F (Zf x (g x) σ s ζ)
        (g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ)) := hL1.clm_apply hv1
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun ζ s' hs' => ?_
    obtain ⟨h1, h2⟩ := hmem s' hs'
    have hs'0 : 0 ≤ s' := by linarith
    refine ((fderiv ℝ F _).le_opNorm _).trans ?_
    have hb := F'_Z_bound F K hK N hF'b g σ x s' (2 * s) hs'0 h2.le ζ
    have hv : ‖g x + (2 * Real.sqrt s')⁻¹ • mv σ (WithLp.toLp 2 ζ)‖ ≤
        (‖g x‖ + c0 * ‖ML σ‖) * Pw ζ := by
      refine (norm_add_le _ _).trans ?_
      have hsq' : 0 < Real.sqrt s' := Real.sqrt_pos.2 (by linarith)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hc : (2 * Real.sqrt s')⁻¹ ≤ c0 := by
        apply inv_anti₀ (by positivity)
        have := Real.sqrt_le_sqrt h1.le
        linarith
      have hmv : ‖mv σ (WithLp.toLp 2 ζ)‖ ≤ ‖ML σ‖ * Pw ζ := by
        refine (norm_mv _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        unfold Pw; linarith
      have hP := one_le_Pw ζ
      have hgx := norm_nonneg (g x)
      have hσ := norm_nonneg (ML σ)
      calc ‖g x‖ + (2 * Real.sqrt s')⁻¹ * ‖mv σ (WithLp.toLp 2 ζ)‖
          ≤ ‖g x‖ * Pw ζ + c0 * (‖ML σ‖ * Pw ζ) := by
            gcongr
            · nlinarith
          _ = (‖g x‖ + c0 * ‖ML σ‖) * Pw ζ := by ring
    have hKa : 0 ≤ K * a ^ N * Pw ζ ^ N :=
      mul_nonneg (mul_nonneg hK (pow_nonneg ha.le N)) (pow_nonneg (Pw_pos ζ).le N)
    calc ‖fderiv ℝ F (Zf x (g x) σ s' ζ)‖ * ‖g x + (2 * Real.sqrt s')⁻¹ • mv σ (WithLp.toLp 2 ζ)‖
        ≤ (K * a ^ N * Pw ζ ^ N) * ((‖g x‖ + c0 * ‖ML σ‖) * Pw ζ) :=
          mul_le_mul hb hv (norm_nonneg _) hKa
      _ = B ζ := by simp only [B]; rw [pow_succ]; ring
  · exact (integrable_Pw_pow (N + 1)).const_mul _
  · refine ae_of_all _ fun ζ s' hs' => ?_
    obtain ⟨h1, -⟩ := hmem s' hs'
    exact hasDeriv_time F hF x (g x) σ s' (by linarith) ζ

include hF hK hFb in
lemma u_cont (η : ℝ) (hη : 0 ≤ η) :
    ContinuousOn (fun s => ∫ ζ, F (Zf x (g x) σ s ζ) ∂Γ d) (Icc 0 η) := by
  have hFc : Continuous F := (F_diff F hF).continuous
  refine continuousOn_of_dominated (bound := fun ζ => (K * aC g σ x η ^ (N + 1)) * Pw ζ ^ (N + 1))
    (fun s _ => (hFc.comp (Zf_cont x (g x) σ s)).aestronglyMeasurable)
    (fun s hs => ae_of_all _ fun ζ => ?_) ((integrable_Pw_pow (N + 1)).const_mul _)
    (ae_of_all _ fun ζ => (hFc.comp (Zf_cont_time x (g x) σ ζ)).continuousOn)
  rw [Real.norm_eq_abs]
  exact F_Z_bound F K hK N hFb g σ x s η hs.1 hs.2 ζ

end gron

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

section comp

variable (F : E d → ℝ) (hF : ContDiff ℝ 2 F) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
  (hFb : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ (N + 1)) (hF'b : ∀ y, ‖fderiv ℝ F y‖ ≤ K * (1 + ‖y‖) ^ N)
  (g : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
  (σ : Matrix (Fin d) (Fin d) ℝ) (c₁ cℓ : ℝ)
  (hgen : ∀ y, fderiv ℝ F y (g y) + (1 / 2) * ∑ i, ∑ j, (σ * σᵀ) i j *
      fderiv ℝ (fderiv ℝ F) y (eb i) (eb j) ≤ -c₁ * F y + cℓ)
  (x : E d)

/-- the error constant `B(x)` -/
noncomputable def Berr : ℝ :=
  K * L * aC g σ x 1 ^ (N + 1) * ∫ ζ, Pw ζ ^ (N + 1) ∂Γ d

lemma Berr_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L) : 0 ≤ Berr K N g L σ x := by
  unfold Berr
  have : 0 ≤ ∫ ζ, Pw ζ ^ (N + 1) ∂Γ d :=
    integral_nonneg fun ζ => pow_nonneg (Pw_pos ζ).le _
  have ha := aC_pos g σ x 1 zero_le_one
  positivity

include hK hF'b hg hL in
lemma err_bound (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    |∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x - g (Zf x (g x) σ s ζ)) ∂Γ d| ≤
      Berr K N g L σ x * Real.sqrt s := by
  set a := aC g σ x 1
  have ha : 0 < a := aC_pos g σ x 1 zero_le_one
  have hsq : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hss : s ≤ Real.sqrt s := by
    have h := Real.sqrt_le_sqrt hs1
    rw [Real.sqrt_one] at h
    calc s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
      _ ≤ Real.sqrt s * 1 := mul_le_mul_of_nonneg_left h hsq
      _ = Real.sqrt s := mul_one _
  rw [← Real.norm_eq_abs]
  have hbound : ∀ ζ, ‖fderiv ℝ F (Zf x (g x) σ s ζ) (g x - g (Zf x (g x) σ s ζ))‖ ≤
      (K * L * a ^ (N + 1) * Real.sqrt s) * Pw ζ ^ (N + 1) := by
    intro ζ
    refine ((fderiv ℝ F _).le_opNorm _).trans ?_
    have h1 := F'_Z_bound F K hK N hF'b g σ x s 1 hs.le hs1 ζ
    have h2 : ‖g x - g (Zf x (g x) σ s ζ)‖ ≤ L * (Real.sqrt s * (a * Pw ζ)) := by
      refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have e : x - Zf x (g x) σ s ζ = -(s • g x + Real.sqrt s • mv σ (WithLp.toLp 2 ζ)) := by
        simp only [Zf]; abel
      rw [e, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs,
        abs_of_nonneg hsq]
      have hmv := norm_mv σ (WithLp.toLp 2 ζ)
      have hgx := norm_nonneg (g x)
      have hσ := norm_nonneg (ML σ)
      have hv := norm_nonneg (WithLp.toLp 2 ζ : E d)
      have hP : Pw ζ = 1 + ‖(WithLp.toLp 2 ζ : E d)‖ := rfl
      have haa : a = 1 + ‖x‖ + 1 * ‖g x‖ + Real.sqrt 1 * ‖ML σ‖ := rfl
      rw [Real.sqrt_one] at haa
      have hx := norm_nonneg x
      have h3 : s * ‖g x‖ ≤ Real.sqrt s * ‖g x‖ := mul_le_mul_of_nonneg_right hss hgx
      have h4 : ‖mv σ (WithLp.toLp 2 ζ)‖ ≤ ‖ML σ‖ * ‖(WithLp.toLp 2 ζ : E d)‖ := hmv
      have h5 : ‖g x‖ + ‖ML σ‖ * ‖(WithLp.toLp 2 ζ : E d)‖ ≤ a * Pw ζ := by
        rw [haa, hP]; nlinarith
      calc s * ‖g x‖ + Real.sqrt s * ‖mv σ (WithLp.toLp 2 ζ)‖
          ≤ Real.sqrt s * ‖g x‖ + Real.sqrt s * (‖ML σ‖ * ‖(WithLp.toLp 2 ζ : E d)‖) := by
            gcongr
        _ = Real.sqrt s * (‖g x‖ + ‖ML σ‖ * ‖(WithLp.toLp 2 ζ : E d)‖) := by ring
        _ ≤ Real.sqrt s * (a * Pw ζ) := mul_le_mul_of_nonneg_left h5 hsq
    have hKa : 0 ≤ K * a ^ N * Pw ζ ^ N :=
      mul_nonneg (mul_nonneg hK (pow_nonneg ha.le N)) (pow_nonneg (Pw_pos ζ).le N)
    calc ‖fderiv ℝ F (Zf x (g x) σ s ζ)‖ * ‖g x - g (Zf x (g x) σ s ζ)‖
        ≤ (K * a ^ N * Pw ζ ^ N) * (L * (Real.sqrt s * (a * Pw ζ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) hKa
      _ = (K * L * a ^ (N + 1) * Real.sqrt s) * Pw ζ ^ (N + 1) := by ring
  refine (norm_integral_le_of_norm_le ((integrable_Pw_pow (N + 1)).const_mul _)
    (ae_of_all _ hbound)).trans ?_
  rw [integral_const_mul]
  unfold Berr
  apply le_of_eq; ring

include hF hK hFb hF'b hg hL hgen in
/-- **The frozen-coefficient bound.** For `0 < η ≤ 1`,
`E F(x + η g(x) + √η σ ξ) ≤ e^{-c₁η} F(x) + (cℓ/c₁)(1 - e^{-c₁η}) + B(x) η^{3/2}`. -/
theorem frozen_bound (hc₁ : 0 < c₁) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ ζ, F (Zf x (g x) σ η ζ) ∂Γ d ≤
      Real.exp (-c₁ * η) * F x + cℓ / c₁ * (1 - Real.exp (-c₁ * η)) +
        Berr K N g L σ x * η ^ (3 / 2 : ℝ) := by
  set u : ℝ → ℝ := fun s => ∫ ζ, F (Zf x (g x) σ s ζ) ∂Γ d with hu
  set B := Berr K N g L σ x
  have hB : 0 ≤ B := Berr_nonneg K N g L σ x hK hL
  set w : ℝ → ℝ := fun s => Real.exp (c₁ * s) * (u s - cℓ / c₁) -
    B * Real.exp (c₁ * η) * s ^ (3 / 2 : ℝ) with hw
  have hderiv : ∀ s ∈ Ioo 0 η, HasDerivAt w
      (Real.exp (c₁ * s) * c₁ * (u s - cℓ / c₁) + Real.exp (c₁ * s) *
        (∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x + (2 * Real.sqrt s)⁻¹ • mv σ (WithLp.toLp 2 ζ))
          ∂Γ d) - B * Real.exp (c₁ * η) * ((3 / 2 : ℝ) * s ^ ((3 / 2 : ℝ) - 1))) s := by
    intro s hs
    have h1 := u_hasDeriv F hF K hK N hFb hF'b g σ x s hs.1
    have he : HasDerivAt (fun s => Real.exp (c₁ * s)) (Real.exp (c₁ * s) * c₁) s := by
      have := ((hasDerivAt_id s).const_mul c₁).exp
      simpa using this
    have hp := Real.hasDerivAt_rpow_const (x := s) (p := (3 / 2 : ℝ)) (Or.inl hs.1.ne')
    have := (he.mul (h1.sub_const (cℓ / c₁))).sub (hp.const_mul (B * Real.exp (c₁ * η)))
    exact this.congr_deriv (by ring)
  have hanti : AntitoneOn w (Icc 0 η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 η)
    · have hc := u_cont F hF K hK N hFb g σ x η hη.le
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc.sub continuousOn_const)).sub (continuousOn_const.mul ?_)
      exact (Real.continuous_rpow_const (by norm_num)).continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hderiv s hs).deriv]
      have hle := deriv_le F hF K hK N hFb hF'b g L hL hg σ c₁ cℓ hgen x s hs.1
      have herr := err_bound F K hK N hF'b g L hL hg σ x s hs.1 (hs.2.le.trans hη1)
      have habs := le_abs_self (∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x - g (Zf x (g x) σ s ζ)) ∂Γ d)
      have hrp : s ^ ((3 / 2 : ℝ) - 1) = Real.sqrt s := by
        rw [Real.sqrt_eq_rpow]; norm_num
      rw [hrp]
      have hes : 0 < Real.exp (c₁ * s) := Real.exp_pos _
      have hesη : Real.exp (c₁ * s) ≤ Real.exp (c₁ * η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le hc₁.le)
      have hsq := Real.sqrt_nonneg s
      set I := ∫ ζ, fderiv ℝ F (Zf x (g x) σ s ζ) (g x + (2 * Real.sqrt s)⁻¹ •
        mv σ (WithLp.toLp 2 ζ)) ∂Γ d
      have key : c₁ * (u s - cℓ / c₁) + I ≤ B * Real.sqrt s := by
        have : c₁ * (cℓ / c₁) = cℓ := by field_simp
        simp only [hu]
        nlinarith
      have hBs : 0 ≤ B * Real.sqrt s := mul_nonneg hB hsq
      calc Real.exp (c₁ * s) * c₁ * (u s - cℓ / c₁) + Real.exp (c₁ * s) * I -
            B * Real.exp (c₁ * η) * (3 / 2 * Real.sqrt s)
          = Real.exp (c₁ * s) * (c₁ * (u s - cℓ / c₁) + I) -
              (3 / 2) * Real.exp (c₁ * η) * (B * Real.sqrt s) := by ring
        _ ≤ Real.exp (c₁ * s) * (B * Real.sqrt s) - (3 / 2) * Real.exp (c₁ * η) * (B * Real.sqrt s) := by
            gcongr
        _ ≤ 0 := by nlinarith
  have hmono := hanti ⟨le_refl 0, hη.le⟩ ⟨hη.le, le_refl η⟩ hη.le
  have hu0 : u 0 = F x := by
    simp only [hu, Zf_zero, integral_const, probReal_univ, one_smul]
  simp only [hw, hu0, mul_zero, Real.exp_zero, one_mul, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
    sub_zero] at hmono
  have hE : Real.exp (-c₁ * η) * Real.exp (c₁ * η) = 1 := by
    rw [← Real.exp_add]; simp
  have hEp : 0 < Real.exp (-c₁ * η) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hmono hEp.le
  have h2 : Real.exp (-c₁ * η) * (Real.exp (c₁ * η) * (u η - cℓ / c₁) - B * Real.exp (c₁ * η) * η ^ (3 / 2 : ℝ))
      = (u η - cℓ / c₁) - B * η ^ (3 / 2 : ℝ) := by
    have : Real.exp (-c₁ * η) * Real.exp (c₁ * η) = 1 := hE
    linear_combination (u η - cℓ / c₁ - B * η ^ (3 / 2 : ℝ)) * this
  rw [h2] at this
  show u η ≤ _
  have h3 : cℓ / c₁ * (1 - Real.exp (-c₁ * η)) = cℓ / c₁ - Real.exp (-c₁ * η) * (cℓ / c₁) := by ring
  rw [h3]
  nlinarith

end comp

end A4


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A4
open A2 GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        have : (0 : ℝ) ≤ t ^ n := by positivity
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * t ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        have : (0 : ℝ) ≤ 2 ^ n := by positivity
        nlinarith

/-- `1 - e^{-t} ≥ t/(1+t)` -/
lemma one_sub_exp_ge (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ≤ 1 - Real.exp (-t) := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h1
  have : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
  linarith

theorem lemma_A_4_main {d : ℕ} (M : Model d)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (cℓ : ℝ) (hcℓ : 0 < cℓ)
    (hgen : ∀ x, generator M.drift M.σ (fun y => V y ^ ℓ) x ≤ -c₁ * V x ^ ℓ + cℓ) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∃ ηℓ : ℝ, 0 < ηℓ ∧ ηℓ < Real.exp (-1) ∧
      ∀ η : ℝ, 0 < η → η ≤ ηℓ →
        Real.exp (-c₁ * η) + Ct * η ^ (3 / 2 : ℝ) < 1 ∧
        ∀ x : EthierKurtz.SDEState d,
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂(emStep M.drift M.σ η x) ≤
            ENNReal.ofReal ((Real.exp (-c₁ * η) + Ct * η ^ (3 / 2 : ℝ)) * V x ^ ℓ
              + (cℓ / c₁ * (1 - Real.exp (-c₁ * η)) + Ct * η ^ (3 / 2 : ℝ))) := by
  obtain ⟨hVc, hV0, ⟨a, A, B, ha, hA, hB, hVab⟩, ⟨C, hC, hgrad⟩, hc₁, -, -⟩ := hV
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  set F : E d → ℝ := fun y => V y ^ (m + 1) with hFdef
  have hF : ContDiff ℝ 2 F := hVc.pow (m + 1)
  set c := A + B
  have hc : 0 < c := by positivity
  have hVb : ∀ y : E d, V y ≤ c * (1 + ‖y‖) ^ 2 := by
    intro y
    have := (hVab y).2
    have hy := norm_nonneg y
    nlinarith
  set N := 2 * m + 1
  set K := c ^ (m + 1) + (m + 1) * c ^ m * C
  have hK : 0 ≤ K := by positivity
  have hFb : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ (N + 1) := by
    intro y
    rw [abs_of_nonneg (pow_nonneg (hV0 y) _)]
    have h1 : F y ≤ c ^ (m + 1) * (1 + ‖y‖) ^ (N + 1) := by
      simp only [hFdef, N]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (hV0 y) (by have := hVb y; nlinarith) _
    have h2 : 0 ≤ (m + 1 : ℝ) * c ^ m * C * (1 + ‖y‖) ^ (N + 1) := by positivity
    nlinarith
  have hF'b : ∀ y, ‖fderiv ℝ F y‖ ≤ K * (1 + ‖y‖) ^ N := by
    intro y
    have hd := ((hVc.differentiable (by norm_num) y).hasFDerivAt.pow (m + 1)).fderiv
    rw [hd, norm_smul, nsmul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by
      have := hV0 y; positivity)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hg1 : ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖) := by
      rw [← norm_gradient]; exact hgrad y
    have hVm : V y ^ m ≤ c ^ m * (1 + ‖y‖) ^ (2 * m) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (hV0 y) (hVb y) m
    have hy : 0 ≤ 1 + ‖y‖ := by positivity
    have h3 : ((m : ℝ) + 1) * V y ^ m * ‖fderiv ℝ V y‖ ≤
        ((m : ℝ) + 1) * (c ^ m * (1 + ‖y‖) ^ (2 * m)) * (C * (1 + ‖y‖)) := by
      gcongr
    have h4 : ((m : ℝ) + 1) * (c ^ m * (1 + ‖y‖) ^ (2 * m)) * (C * (1 + ‖y‖)) =
        ((m + 1) * c ^ m * C) * (1 + ‖y‖) ^ N := by
      simp only [N]; rw [pow_succ]; ring
    have h5 : 0 ≤ c ^ (m + 1) * (1 + ‖y‖) ^ N := by positivity
    calc ((m : ℝ) + 1) * V y ^ m * ‖fderiv ℝ V y‖ ≤ ((m + 1) * c ^ m * C) * (1 + ‖y‖) ^ N := by
          rw [← h4]; exact h3
      _ ≤ K * (1 + ‖y‖) ^ N := by simp only [K]; nlinarith
  -- the drift
  set g := M.drift
  set L := M.Cop
  have hL : 0 ≤ L := Cop_nonneg M
  have hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖ := drift_lip_Cop M
  have hgen' : ∀ y, fderiv ℝ F y (g y) + (1 / 2) * ∑ i, ∑ j, (M.σ * M.σᵀ) i j *
      fderiv ℝ (fderiv ℝ F) y (eb i) (eb j) ≤ -c₁ * F y + cℓ := by
    intro y
    have := hgen y
    unfold generator at this
    rw [inner_gradient] at this
    simp_rw [partial2_eq F hF] at this
    exact this
  -- the error constant is `≤ C' (1 + V^ℓ)`
  set Mm := ∫ ζ, Pw ζ ^ (N + 1) ∂Γ d
  have hMm : 0 ≤ Mm := integral_nonneg fun ζ => pow_nonneg (Pw_pos ζ).le _
  set c2 := 1 + ‖g 0‖ + L + ‖ML M.σ‖
  have hc2 : 1 ≤ c2 := by have := norm_nonneg (g 0); have := norm_nonneg (ML M.σ); linarith
  set Ct := K * L * Mm * (c2 ^ (N + 1) * 2 ^ (N + 1) * (1 + (a⁻¹) ^ (m + 1))) + 1
  have hCt : 0 < Ct := by positivity
  have hBerr : ∀ x : E d, Berr K N g L M.σ x ≤ Ct * (1 + F x) := by
    intro x
    unfold Berr
    have haC : aC g M.σ x 1 ≤ c2 * (1 + ‖x‖) := by
      unfold aC
      rw [Real.sqrt_one, one_mul, one_mul]
      have h1 : ‖g x‖ ≤ ‖g 0‖ + L * ‖x‖ := by
        have := hg x 0; rw [sub_zero] at this
        have := norm_sub_norm_le (g x) (g 0); linarith
      have hx := norm_nonneg x
      have := norm_nonneg (g 0); have := norm_nonneg (ML M.σ)
      simp only [c2]; nlinarith
    have hpow : aC g M.σ x 1 ^ (N + 1) ≤ c2 ^ (N + 1) * 2 ^ (N + 1) * (1 + ‖x‖ ^ (N + 1)) := by
      calc aC g M.σ x 1 ^ (N + 1) ≤ (c2 * (1 + ‖x‖)) ^ (N + 1) :=
            pow_le_pow_left₀ (aC_pos g M.σ x 1 zero_le_one).le haC _
        _ = c2 ^ (N + 1) * (1 + ‖x‖) ^ (N + 1) := mul_pow _ _ _
        _ ≤ c2 ^ (N + 1) * (2 ^ (N + 1) * (1 + ‖x‖ ^ (N + 1))) :=
            mul_le_mul_of_nonneg_left (one_add_pow_le _ (norm_nonneg x) _) (by positivity)
        _ = _ := by ring
    have hxV : ‖x‖ ^ (N + 1) ≤ (a⁻¹) ^ (m + 1) * F x := by
      simp only [hFdef, N]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, ← mul_pow]
      apply pow_le_pow_left₀ (sq_nonneg _)
      have := (hVab x).1
      rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith
    have hF0 : 0 ≤ F x := pow_nonneg (hV0 x) _
    have hai : 0 ≤ (a⁻¹) ^ (m + 1) := by positivity
    have h1 : 1 + ‖x‖ ^ (N + 1) ≤ (1 + (a⁻¹) ^ (m + 1)) * (1 + F x) := by nlinarith
    have hKLM : 0 ≤ K * L * Mm := by positivity
    calc K * L * aC g M.σ x 1 ^ (N + 1) * Mm
        = (K * L * Mm) * aC g M.σ x 1 ^ (N + 1) := by ring
      _ ≤ (K * L * Mm) * (c2 ^ (N + 1) * 2 ^ (N + 1) * (1 + ‖x‖ ^ (N + 1))) :=
          mul_le_mul_of_nonneg_left hpow hKLM
      _ ≤ (K * L * Mm) * (c2 ^ (N + 1) * 2 ^ (N + 1) * ((1 + (a⁻¹) ^ (m + 1)) * (1 + F x))) := by
          gcongr
      _ = (K * L * Mm * (c2 ^ (N + 1) * 2 ^ (N + 1) * (1 + (a⁻¹) ^ (m + 1)))) * (1 + F x) := by ring
      _ ≤ Ct * (1 + F x) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          simp only [Ct]; linarith
  -- the threshold
  set ηℓ := min (Real.exp (-1) / 2) (min (1 / c₁) ((c₁ / (4 * Ct)) ^ 2))
  have hexp1 : Real.exp (-1) / 2 ≤ 1 := by
    have := Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num); linarith
  refine ⟨Ct, hCt, ηℓ, by positivity, ?_, fun η hη hηℓ => ⟨?_, fun x => ?_⟩⟩
  · have := Real.exp_pos (-1)
    calc ηℓ ≤ Real.exp (-1) / 2 := min_le_left _ _
      _ < Real.exp (-1) := by linarith
  · -- `γ̌ < 1`
    have h1 : η ≤ 1 / c₁ := hηℓ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η ≤ (c₁ / (4 * Ct)) ^ 2 := hηℓ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc1η : c₁ * η ≤ 1 := by rw [le_div_iff₀ hc₁] at h1; linarith
    have hsq : Real.sqrt η ≤ c₁ / (4 * Ct) := by
      calc Real.sqrt η ≤ Real.sqrt ((c₁ / (4 * Ct)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = c₁ / (4 * Ct) := Real.sqrt_sq (by positivity)
    have hrp : η ^ (3 / 2 : ℝ) = η * Real.sqrt η := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hη, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hCs : Ct * Real.sqrt η ≤ c₁ / 4 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      have := mul_le_mul_of_nonneg_left hsq hCt.le
      rw [mul_div_assoc', mul_comm Ct c₁, mul_div_mul_comm, div_self hCt.ne', mul_one] at this
      linarith [show c₁ / 4 * 4 = c₁ by ring]
    have h3 := one_sub_exp_ge (c₁ * η) (by positivity)
    have h4 : c₁ * η / 2 ≤ c₁ * η / (1 + c₁ * η) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [hrp, show -c₁ * η = -(c₁ * η) by ring]
    have : Ct * (η * Real.sqrt η) ≤ c₁ * η / 4 := by
      have := mul_le_mul_of_nonneg_left hCs hη.le
      nlinarith
    have hpos : 0 < c₁ * η := by positivity
    linarith
  · -- the moment bound
    have hη1 : η ≤ 1 := hηℓ.trans ((min_le_left _ _).trans hexp1)
    have hbd := frozen_bound F hF K hK N hFb hF'b g L hL hg M.σ c₁ cℓ hgen' x hc₁ η hη hη1
    have hB := hBerr x
    have hF0 : 0 ≤ F x := pow_nonneg (hV0 x) _
    have hrp0 : 0 ≤ η ^ (3 / 2 : ℝ) := Real.rpow_nonneg hη.le _
    have hint : Integrable (fun ζ => F (Zf x (g x) M.σ η ζ)) (Γ d) :=
      int_of_bound _ ((F_diff F hF).continuous.comp (Zf_cont x (g x) M.σ η)) _ _
        (F_Z_bound F K hK N hFb g M.σ x η η hη.le le_rfl)
    have hmeasF : Measurable fun y : E d => ENNReal.ofReal (V y ^ (m + 1)) :=
      ENNReal.measurable_ofReal.comp ((F_diff F hF).continuous.measurable)
    have hmap : Continuous (emMap M.drift M.σ η x) :=
      (emMap_cont M.drift (drift_cont M) M.σ η).comp (Continuous.prodMk_right x)
    rw [emStep_eq, ← map_pi_eq_stdGaussian, lintegral_map hmeasF hmap.measurable]
    have e1 : ∫⁻ a, ENNReal.ofReal (V (emMap M.drift M.σ η x a) ^ (m + 1))
        ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2)) =
        ∫⁻ ζ, ENNReal.ofReal (V (emMap M.drift M.σ η x (WithLp.toLp 2 ζ)) ^ (m + 1))
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
      lintegral_map (hmeasF.comp hmap.measurable) (PiLp.continuous_toLp 2 _).measurable
    rw [e1]
    have e : ∀ ζ : Fin d → ℝ, ENNReal.ofReal (V (emMap M.drift M.σ η x (WithLp.toLp 2 ζ)) ^ (m + 1)) =
        ENNReal.ofReal (F (Zf x (g x) M.σ η ζ)) := fun ζ => rfl
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ζ => pow_nonneg (hV0 _) _)]
    apply ENNReal.ofReal_le_ofReal
    have : Berr K N g L M.σ x * η ^ (3 / 2 : ℝ) ≤ Ct * (1 + F x) * η ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hB hrp0
    calc ∫ ζ, F (Zf x (g x) M.σ η ζ) ∂Γ d
        ≤ Real.exp (-c₁ * η) * F x + cℓ / c₁ * (1 - Real.exp (-c₁ * η)) +
            Berr K N g L M.σ x * η ^ (3 / 2 : ℝ) := hbd
      _ ≤ Real.exp (-c₁ * η) * F x + cℓ / c₁ * (1 - Real.exp (-c₁ * η)) +
            Ct * (1 + F x) * η ^ (3 / 2 : ℝ) := by linarith
      _ = _ := by simp only [hFdef]; ring

end A4

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (cℓ : ℝ) (hcℓ : 0 < cℓ)
    (hgen : ∀ x, generator M.drift M.σ (fun y => V y ^ ℓ) x ≤ -c₁ * V x ^ ℓ + cℓ) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∃ ηℓ : ℝ, 0 < ηℓ ∧ ηℓ < Real.exp (-1) ∧
      ∀ η : ℝ, 0 < η → η ≤ ηℓ →
        Real.exp (-c₁ * η) + Ct * η ^ (3 / 2 : ℝ) < 1 ∧
        ∀ x : EthierKurtz.SDEState d,
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂(emStep M.drift M.σ η x) ≤
            ENNReal.ofReal ((Real.exp (-c₁ * η) + Ct * η ^ (3 / 2 : ℝ)) * V x ^ ℓ
              + (cℓ / c₁ * (1 - Real.exp (-c₁ * η)) + Ct * η ^ (3 / 2 : ℝ))) :=
  A4.lemma_A_4_main M V c₁ c₁' hV ℓ hℓ cℓ hcℓ hgen
