-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_38_sign_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:29:33.846706+00:00
-- url     : https://prove2.me/submissions/fd7ea1ea-747a-42b5-88ca-8c151415c7c4

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open MeasureTheory ProbabilityTheory Matrix WithLp Complex STOC2027BoolCSP.Approximation
open scoped RealInnerProductSpace ENNReal NNReal

namespace PipeEq38

theorem map_stdGaussian_mulVec {κ μι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μι]
    [DecidableEq μι] (A : Matrix μι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => toLp 2 (A *ᵥ ofLp x)) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) := by
    have : (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) =
        Matrix.toEuclideanLin A := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hPSD, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop)]
  have hin : ∀ x : EuclideanSpace ℝ κ,
      ⟪toLp 2 (A *ᵥ ofLp x), t⟫ = ⟪x, toLp 2 (Aᵀ *ᵥ ofLp t)⟫ := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [hin]
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  have : ∑ i, (Aᵀ *ᵥ ofLp t) i ^ 2 = ofLp t ⬝ᵥ (A * Aᵀ) *ᵥ ofLp t := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct]
    simp [sq]
  rw [neg_div, this]

/-- The law of `A Z`, `Z` standard Gaussian on `ℝ^m`, is the image of `N(0, A Aᵀ)`. -/
theorem pi_map_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun z => A *ᵥ z) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (A * Aᵀ)).map ofLp := by
  have hpi : Measure.pi (fun _ : Fin m => gaussianReal 0 1) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp _ _)
      (WithLp.measurable_toLp _ _)]
    have : (ofLp ∘ toLp 2 : (Fin m → ℝ) → (Fin m → ℝ)) = id := by funext x; rfl
    rw [this, Measure.map_id]
  have hlin : Measurable fun z : Fin m → ℝ => A *ᵥ z :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have hlin2 : Measurable fun x : EuclideanSpace ℝ (Fin m) => toLp 2 (A *ᵥ ofLp x) := by
    have : (fun x : EuclideanSpace ℝ (Fin m) => toLp 2 (A *ᵥ ofLp x)) =
        Matrix.toEuclideanLin A := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hpi, Measure.map_map hlin (WithLp.measurable_ofLp _ _), ← map_stdGaussian_mulVec,
    Measure.map_map (WithLp.measurable_ofLp _ _) hlin2]
  rfl


/-- `N(0,1)` puts mass at most `h` on `[-h, h]` (its density is at most `1/√(2π) ≤ 1/2`). -/
theorem gauss_small_ball (h : ℝ) (hh : 0 ≤ h) : (gaussianReal 0 1).real (Set.Icc (-h) h) ≤ h := by
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      push_cast; nlinarith [Real.pi_gt_three]
    have he : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by positivity
      linarith [neg_div (2 * ((1 : ℝ≥0) : ℝ)) ((x - 0) ^ 2)]
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    have hpos : 0 ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
    calc (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left he hpos
      _ ≤ 1 / 2 := by rw [mul_one]; exact hinv
  have hmeas : gaussianReal 0 1 (Set.Icc (-h) h) ≤ ENNReal.ofReal h := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ∫⁻ x in Set.Icc (-h) h, gaussianPDF 0 1 x
        ≤ ∫⁻ _x in Set.Icc (-h) h, ENNReal.ofReal (1 / 2) := lintegral_mono hpdf
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (h - -h) := by
          rw [setLIntegral_const, Real.volume_Icc]
      _ = ENNReal.ofReal h := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [measureReal_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
  rwa [ENNReal.toReal_ofReal hh] at this

theorem gauss_abs_integrable : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  have h1 : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  exact h1.abs

theorem gauss_abs_le : ∫ x, |x| ∂(gaussianReal 0 1) ≤ 1 := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hvar : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  have hb : ∀ x : ℝ, |x| ≤ (1 + x ^ 2) / 2 := by
    intro x; nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  calc ∫ x, |x| ∂(gaussianReal 0 1) ≤ ∫ x, (1 + x ^ 2) / 2 ∂(gaussianReal 0 1) :=
        integral_mono gauss_abs_integrable ((integrable_const 1).add hsq |>.div_const 2) hb
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const 1) hsq, hvar]; simp

/-- Matrix entries are bounded by the operator norm. -/
theorem abs_entry_le_opNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |M i j| ≤ opNorm M := by
  classical
  have h1 : M i j = (Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)) i := by
    rw [EuclideanSpace.single, Matrix.toEuclideanCLM_toLp]
    simp
  rw [h1, ← Real.norm_eq_abs, opNorm]
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)) i‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by rw [PiLp.norm_single]; simp

end PipeEq38

open PipeEq38 in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (Z Zt : Ω → Fin N → ℝ) (hZm : Measurable Z)
    (hZtm : Measurable Zt) (hZ : P.map Z = Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (κ : ℝ) (hint : ∀ j, Integrable (fun ω => |Z ω j - Zt ω j|) P)
    (hκ : ∀ j, ∫ ω, |Z ω j - Zt ω j| ∂P ≤ κ)
    (A At : Matrix (Fin N) (Fin N) ℝ) (hA : ∀ i, ∑ j, A i j ^ 2 = 1)
    (μ : ℝ) (hμ : opNorm (At - A) ≤ μ) (hμ1 : μ ≤ 1) (h0 : ℝ) (hh0 : 0 < h0) :
    P.real {ω | ∃ i, ConjInstance.signB ((At *ᵥ Zt ω) i) ≠ ConjInstance.signB ((A *ᵥ Z ω) i)} ≤
      N * (h0 + N * (μ + 2 * κ) / h0) := by
  classical
  have hμ0 : 0 ≤ μ := le_trans (norm_nonneg _) hμ
  -- entry bounds
  have hE : ∀ i j, |At i j - A i j| ≤ μ := fun i j =>
    (abs_entry_le_opNorm (At - A) i j).trans hμ
  have hAij : ∀ i j, |A i j| ≤ 1 := by
    intro i j
    have h1 : A i j ^ 2 ≤ ∑ j', A i j' ^ 2 :=
      Finset.single_le_sum (f := fun j' => A i j' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hA i] at h1
    rw [abs_le]; constructor <;> nlinarith
  have hAt : ∀ i j, |At i j| ≤ 2 := by
    intro i j
    have := abs_sub_abs_le_abs_sub (At i j) (A i j)
    linarith [hE i j, hAij i j]
  -- coordinates of `Z`
  have hZj : ∀ j, P.map (fun ω => Z ω j) = gaussianReal 0 1 := by
    intro j
    have : (fun ω => Z ω j) = (fun z : Fin N → ℝ => z j) ∘ Z := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) hZm, hZ]
    exact (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) j).map_eq
  have hZint : ∀ j, Integrable (fun ω => |Z ω j|) P := by
    intro j
    have h := gauss_abs_integrable
    rw [← hZj j] at h
    exact h.comp_measurable ((measurable_pi_apply j).comp hZm)
  have hZabs : ∀ j, ∫ ω, |Z ω j| ∂P ≤ 1 := by
    intro j
    have h := gauss_abs_le
    have hmj : Measurable (fun ω => Z ω j) := (measurable_pi_apply j).comp hZm
    rw [← hZj j, integral_map hmj.aemeasurable
      (continuous_abs.measurable.aestronglyMeasurable)] at h
    exact h
  -- the ideal scores are standard normal
  have hS : ∀ i, P.map (fun ω => (A *ᵥ Z ω) i) = gaussianReal 0 1 := by
    intro i
    have hlin : Measurable fun z : Fin N → ℝ => A *ᵥ z :=
      (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
    have : (fun ω => (A *ᵥ Z ω) i) = (fun z : Fin N → ℝ => z i) ∘ (fun z => A *ᵥ z) ∘ Z := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply i) (hlin.comp hZm),
      ← Measure.map_map hlin hZm, hZ, pi_map_mulVec,
      Measure.map_map (measurable_pi_apply i) (WithLp.measurable_ofLp _ _)]
    have hpsd : (A * Aᵀ).PosSemidef := by
      simpa using Matrix.posSemidef_self_mul_conjTranspose A
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin N)))
      hpsd (i := i)
    have hii : (A * Aᵀ) i i = 1 := by
      rw [Matrix.mul_apply, ← hA i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, sq]
    have hc : ((fun z : Fin N → ℝ => z i) ∘ ofLp) =
        (fun x : EuclideanSpace ℝ (Fin N) => x i) := rfl
    rw [hc, hmp.map_eq, hii]
    simp
  -- measurability of the scores
  have hlinA : Measurable fun z : Fin N → ℝ => A *ᵥ z :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have hlinAt : Measurable fun z : Fin N → ℝ => At *ᵥ z :=
    (Matrix.mulVecLin At).continuous_of_finiteDimensional.measurable
  have hSm : ∀ i, Measurable fun ω => (A *ᵥ Z ω) i := fun i =>
    (measurable_pi_apply i).comp (hlinA.comp hZm)
  have hStm : ∀ i, Measurable fun ω => (At *ᵥ Zt ω) i := fun i =>
    (measurable_pi_apply i).comp (hlinAt.comp hZtm)
  -- the expected score error
  have hdiff : ∀ i ω, |(At *ᵥ Zt ω) i - (A *ᵥ Z ω) i| ≤
      ∑ j, (μ * |Z ω j| + 2 * |Z ω j - Zt ω j|) := by
    intro i ω
    have e : (At *ᵥ Zt ω) i - (A *ᵥ Z ω) i =
        ∑ j, ((At i j - A i j) * Z ω j + At i j * (Zt ω j - Z ω j)) := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (Zt ω j)]
    have h1 := mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (Z ω j))
    have h2 := mul_le_mul_of_nonneg_right (hAt i j) (abs_nonneg (Z ω j - Zt ω j))
    linarith
  have hgint : Integrable (fun ω => ∑ j, (μ * |Z ω j| + 2 * |Z ω j - Zt ω j|)) P :=
    integrable_finsetSum _ fun j _ => ((hZint j).const_mul μ).add ((hint j).const_mul 2)
  have hgle : ∫ ω, ∑ j, (μ * |Z ω j| + 2 * |Z ω j - Zt ω j|) ∂P ≤ N * (μ + 2 * κ) := by
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ω => μ * |Z ω j| + 2 * |Z ω j - Zt ω j|) P :=
      fun j _ => ((hZint j).const_mul μ).add ((hint j).const_mul 2)
    rw [integral_finsetSum _ hi]
    have : ∀ j : Fin N, ∫ ω, (μ * |Z ω j| + 2 * |Z ω j - Zt ω j|) ∂P ≤ μ + 2 * κ := by
      intro j
      rw [integral_add ((hZint j).const_mul μ) ((hint j).const_mul 2), integral_const_mul,
        integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hZabs j) hμ0
      linarith [hκ j]
    calc ∑ j : Fin N, ∫ ω, (μ * |Z ω j| + 2 * |Z ω j - Zt ω j|) ∂P
        ≤ ∑ _j : Fin N, (μ + 2 * κ) := Finset.sum_le_sum fun j _ => this j
      _ = N * (μ + 2 * κ) := by simp; ring
  have herr : ∀ i, ∫ ω, |(At *ᵥ Zt ω) i - (A *ᵥ Z ω) i| ∂P ≤ N * (μ + 2 * κ) := fun i =>
    (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hgint
      (ae_of_all _ fun ω => hdiff i ω)).trans hgle
  have herrint : ∀ i, Integrable (fun ω => |(At *ᵥ Zt ω) i - (A *ᵥ Z ω) i|) P := fun i =>
    hgint.mono' (((hStm i).sub (hSm i)).abs).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hdiff i ω)
  -- the event inclusion
  set B : Fin N → Set Ω := fun i => {ω | |(A *ᵥ Z ω) i| ≤ h0}
  set Cc : Fin N → Set Ω := fun i => {ω | h0 ≤ |(At *ᵥ Zt ω) i - (A *ᵥ Z ω) i|}
  have hsub : {ω | ∃ i, ConjInstance.signB ((At *ᵥ Zt ω) i) ≠ ConjInstance.signB ((A *ᵥ Z ω) i)} ⊆
      ⋃ i, (B i ∪ Cc i) := by
    rintro ω ⟨i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, B, Cc, not_or, not_le] at hc
    obtain ⟨h1, h2⟩ := hc
    apply hi
    rw [abs_lt] at h2
    rcases lt_abs.1 h1 with h3 | h3
    · have : 0 ≤ (At *ᵥ Zt ω) i := by linarith
      simp [ConjInstance.signB, this, h3.le.trans' hh0.le]
    · have h4 : (At *ᵥ Zt ω) i < 0 := by linarith
      have h5 : (A *ᵥ Z ω) i < 0 := by linarith
      simp [ConjInstance.signB, not_le.2 h4, not_le.2 h5]
  have hB : ∀ i, P.real (B i) ≤ h0 := by
    intro i
    have : B i = (fun ω => (A *ᵥ Z ω) i) ⁻¹' Set.Icc (-h0) h0 := by
      ext ω; simp [B, abs_le]
    rw [this, ← map_measureReal_apply (hSm i) measurableSet_Icc, hS i]
    exact gauss_small_ball h0 hh0.le
  have hC : ∀ i, P.real (Cc i) ≤ N * (μ + 2 * κ) / h0 := by
    intro i
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) (herrint i) h0
    rw [le_div_iff₀ hh0, mul_comm]
    exact hm.trans (herr i)
  calc P.real {ω | ∃ i, ConjInstance.signB ((At *ᵥ Zt ω) i) ≠ ConjInstance.signB ((A *ᵥ Z ω) i)}
      ≤ P.real (⋃ i, (B i ∪ Cc i)) := measureReal_mono hsub
    _ ≤ ∑ i, P.real (B i ∪ Cc i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin N, (h0 + N * (μ + 2 * κ) / h0) := Finset.sum_le_sum fun i _ =>
        (measureReal_union_le _ _).trans (add_le_add (hB i) (hC i))
    _ = N * (h0 + N * (μ + 2 * κ) / h0) := by simp; ring
