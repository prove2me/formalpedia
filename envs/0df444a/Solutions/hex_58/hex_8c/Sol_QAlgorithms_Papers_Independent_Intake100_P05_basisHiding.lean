-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P05.basisHiding
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T16:28:03.20776+00:00
-- url     : https://prove2.me/submissions/31250d22-f48c-4492-8c4c-40ddaa56c72d

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_56.hex_75.Def_QAlgorithms_Papers_Independent_Intake100_P05

noncomputable section

open MeasureTheory ProbabilityTheory
open QAlgorithms.Papers.Independent.Intake100.P05
open QAlgorithms.Papers.Independent.Dependency50.P30 (thermalEntropyBits)

attribute [local instance] Classical.propDecidable Classical.decEq

lemma bh_wave_true (V a q t : ℝ) (hV : 0 < V) :
    squeezedWave V true a q * star (squeezedWave V true a t) =
      ((Real.sqrt (2 * Real.pi * V))⁻¹ : ℂ) *
        Complex.exp (((-(q ^ 2 + t ^ 2) / (4 * V) : ℝ) : ℂ)) *
        Complex.exp (((q - t) / 2 * a : ℝ) * Complex.I) := by
  simp only [squeezedWave, if_true, sub_zero, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, map_add, Complex.conj_I]
  have hc : ((Real.sqrt (Real.sqrt (2 * Real.pi * V)) : ℂ))⁻¹ *
      ((Real.sqrt (Real.sqrt (2 * Real.pi * V)) : ℂ))⁻¹ = ((Real.sqrt (2 * Real.pi * V) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  calc _ = (((Real.sqrt (Real.sqrt (2 * Real.pi * V)) : ℂ))⁻¹ *
      ((Real.sqrt (Real.sqrt (2 * Real.pi * V)) : ℂ))⁻¹) *
        (Complex.exp (((-q ^ 2 / (4 * V) : ℝ) : ℂ) + Complex.I * ((a * q / 2 : ℝ) : ℂ)) *
         Complex.exp (((-t ^ 2 / (4 * V) : ℝ) : ℂ) + -Complex.I * ((a * t / 2 : ℝ) : ℂ))) := by ring
    _ = _ := by
      rw [hc, ← Complex.exp_add, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast; ring

lemma bh_avg_true (V Va : ℝ) (hV : 1 ≤ V) (hVa : 0 ≤ Va) (hmod : Va + 1 / V = V) (q t : ℝ) :
    averagedKernel V Va true q t = thermalPositionKernel V q t := by
  have hV0 : 0 < V := by linarith
  unfold averagedKernel preparedKernel
  simp_rw [bh_wave_true V _ q t hV0]
  rw [integral_const_mul]
  have hcf := charFun_gaussianReal (μ := 0) (v := Va.toNNReal) ((q - t) / 2)
  rw [charFun_apply_real] at hcf
  have hint : ∫ a, Complex.exp (((q - t) / 2 * a : ℝ) * Complex.I) ∂normalLaw Va =
      Complex.exp (-(((Va.toNNReal : ℝ) : ℂ)) * (((q - t) / 2 : ℝ) : ℂ) ^ 2 / 2) := by
    unfold normalLaw
    simp only [Complex.ofReal_mul] at hcf ⊢
    rw [hcf]; congr 1; push_cast; ring
  rw [hint]
  unfold thermalPositionKernel
  rw [Real.coe_toNNReal _ hVa, mul_assoc, ← Complex.exp_add]
  congr 2
  have hV' : V ≠ 0 := hV0.ne'
  have hVa' : Va = V - 1 / V := by linarith
  rw [hVa']
  push_cast
  field_simp
  ring

lemma bh_wave_false (V a q t : ℝ) (hV : 0 < V) :
    squeezedWave V false a q * star (squeezedWave V false a t) =
      ((Real.sqrt (2 * Real.pi * (1 / V)))⁻¹ : ℂ) *
        Complex.exp (((-(V * ((q - a) ^ 2 + (t - a) ^ 2)) / 4) : ℝ) : ℂ) := by
  simp only [squeezedWave, Bool.false_eq_true, if_false, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, map_add, Complex.conj_I, mul_zero, zero_div,
    Complex.ofReal_zero, add_zero]
  have hc : ((Real.sqrt (Real.sqrt (2 * Real.pi * (1 / V))) : ℂ))⁻¹ *
      ((Real.sqrt (Real.sqrt (2 * Real.pi * (1 / V))) : ℂ))⁻¹ =
        ((Real.sqrt (2 * Real.pi * (1 / V)) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  calc _ = (((Real.sqrt (Real.sqrt (2 * Real.pi * (1 / V))) : ℂ))⁻¹ *
      ((Real.sqrt (Real.sqrt (2 * Real.pi * (1 / V))) : ℂ))⁻¹) *
        (Complex.exp (((-(q - a) ^ 2 / (4 * (1 / V)) : ℝ) : ℂ)) *
         Complex.exp (((-(t - a) ^ 2 / (4 * (1 / V)) : ℝ) : ℂ))) := by ring
    _ = _ := by
      rw [hc, ← Complex.exp_add]
      congr 2
      push_cast; field_simp; ring

lemma bh_gauss_real (B C D : ℝ) (hB : 0 < B) :
    ∫ a : ℝ, Real.exp (-B * a ^ 2 + C * a + D) =
      Real.sqrt (Real.pi / B) * Real.exp (D + C ^ 2 / (4 * B)) := by
  have h : ∀ a : ℝ, Real.exp (-B * a ^ 2 + C * a + D) =
      Real.exp (D + C ^ 2 / (4 * B)) * Real.exp (-B * (a - C / (2 * B)) ^ 2) := by
    intro a; rw [← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun a => Real.exp (-B * a ^ 2)),
    integral_gaussian]
  ring

lemma bh_avg_false (V Va : ℝ) (hV : 1 ≤ V) (hVa : 0 ≤ Va) (hmod : Va + 1 / V = V) (q t : ℝ) :
    averagedKernel V Va false q t = thermalPositionKernel V q t := by
  have hV0 : 0 < V := by linarith
  unfold averagedKernel preparedKernel
  simp_rw [bh_wave_false V _ q t hV0]
  rcases hVa.eq_or_lt with h0 | hpos
  · have hV1 : V = 1 := by
      rw [← h0] at hmod
      field_simp at hmod
      nlinarith
    subst hV1
    rw [normalLaw, ← h0]
    simp only [Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac]
    unfold thermalPositionKernel
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  · have hVa' : Va.toNNReal ≠ 0 := by simp [hpos]
    rw [normalLaw, integral_gaussianReal_eq_integral_smul hVa']
    set B : ℝ := V ^ 2 / (2 * Va) with hB
    have hBpos : 0 < B := by positivity
    have hpt : ∀ a : ℝ, gaussianPDFReal 0 Va.toNNReal a •
        (((Real.sqrt (2 * Real.pi * (1 / V)))⁻¹ : ℂ) *
          Complex.exp (((-(V * ((q - a) ^ 2 + (t - a) ^ 2)) / 4) : ℝ) : ℂ)) =
        (((Real.sqrt (2 * Real.pi * Va))⁻¹ * (Real.sqrt (2 * Real.pi * (1 / V)))⁻¹ *
          Real.exp (-B * a ^ 2 + (V * (q + t) / 2) * a + (-(V * (q ^ 2 + t ^ 2)) / 4)) : ℝ) : ℂ) := by
      intro a
      rw [gaussianPDFReal, Real.coe_toNNReal _ hVa, Complex.real_smul]
      push_cast
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      have hrel : Va * V = V ^ 2 - 1 := by field_simp at hmod; linarith
      have hrelC : (Va : ℂ) * V = (V : ℂ) ^ 2 - 1 := by exact_mod_cast hrel
      have hVaC : (Va : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hB]; push_cast
      field_simp
      first
        | linear_combination (-2 * (a : ℂ) ^ 2) * hrelC
        | linear_combination (2 * (a : ℂ) ^ 2) * hrelC
        | linear_combination (-4 * (a : ℂ) ^ 2) * hrelC
        | linear_combination (4 * (a : ℂ) ^ 2) * hrelC
        | linear_combination (-(a : ℂ) ^ 2) * hrelC
        | linear_combination ((a : ℂ) ^ 2) * hrelC
    simp_rw [hpt]
    rw [integral_complex_ofReal, integral_const_mul, bh_gauss_real B _ _ hBpos]
    have hrel : Va * V = V ^ 2 - 1 := by field_simp at hmod; linarith
    have hs : (Real.sqrt (2 * Real.pi * Va))⁻¹ * (Real.sqrt (2 * Real.pi * (1 / V)))⁻¹ *
        Real.sqrt (Real.pi / B) = (Real.sqrt (2 * Real.pi * V))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
      congr 1
      rw [hB]
      field_simp
    have he : -(V * (q ^ 2 + t ^ 2)) / 4 + (V * (q + t) / 2) ^ 2 / (4 * B) =
        -(q + t) ^ 2 / (8 * V) - V * (q - t) ^ 2 / 8 := by
      rw [hB]
      field_simp
      linear_combination (8 * (q + t) ^ 2) * hrel
    unfold thermalPositionKernel
    rw [← mul_assoc, hs, he]
    push_cast
    ring

lemma bh_normSq (V : ℝ) (hV : 0 < V) (r : Bool) (a x : ℝ) :
    Complex.normSq (squeezedWave V r a x) =
      gaussianPDFReal (if r then 0 else a) (if r then V else 1 / V).toNNReal x := by
  have hs : 0 < (if r then V else 1 / V) := by split_ifs <;> positivity
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le]
  simp only [squeezedWave]
  generalize (if r then V else 1 / V) = s at *
  generalize (if r then (0:ℝ) else a) = m
  generalize (if r then a * x / 2 else (0:ℝ)) = v
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_sub]
  rw [mul_pow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp
  ring

lemma bh_wave_cont (V : ℝ) (r : Bool) (a : ℝ) : Continuous (squeezedWave V r a) := by
  cases r <;> (unfold squeezedWave; simp only [Bool.false_eq_true, if_false, if_true]; fun_prop)

lemma bh_wave_norm_le (V : ℝ) (hV : 0 < V) (r : Bool) (a x : ℝ) :
    ‖squeezedWave V r a x‖ ≤ (Real.sqrt (Real.sqrt (2 * Real.pi * (if r then V else 1 / V))))⁻¹ := by
  have hs : 0 < (if r then V else 1 / V) := by split_ifs <;> positivity
  simp only [squeezedWave]
  generalize (if r then V else 1 / V) = s at *
  generalize (if r then (0:ℝ) else a) = m
  generalize (if r then a * x / 2 else (0:ℝ)) = v
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_sub]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg (x - m)]
  · positivity

lemma bh_psd_rank_one {X : Type*} (f : X → ℂ) (s : Finset X) (c : X → ℂ) :
    (∑ x ∈ s, ∑ y ∈ s, star (c x) * (f x * star (f y)) * c y) =
      ((Complex.normSq (∑ x ∈ s, star (c x) * f x) : ℝ) : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp only [star_mul', star_star]; ring

lemma bh_prepared_density (V : ℝ) (hV : 0 < V) (r : Bool) (a : ℝ) :
    IsContinuousDensityKernel volume (preparedKernel V r a) := by
  have hs : (if r then V else 1 / V).toNNReal ≠ 0 := by
    have : 0 < (if r then V else 1 / V) := by split_ifs <;> positivity
    simpa using this
  have hdiag : ∀ x, (preparedKernel V r a x x).re =
      gaussianPDFReal (if r then 0 else a) (if r then V else 1 / V).toNNReal x := by
    intro x
    rw [← bh_normSq V hV r a x, preparedKernel, Complex.star_def, Complex.mul_conj]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold preparedKernel
    exact ((bh_wave_cont V r a).comp continuous_fst).mul
      ((bh_wave_cont V r a).comp continuous_snd).star
  · intro x y; simp only [preparedKernel, star_mul', star_star]; ring
  · intro s c
    simp only [preparedKernel]
    rw [bh_psd_rank_one]
    exact ⟨Complex.ofReal_im _, by simp [Complex.normSq_nonneg]⟩
  · simp_rw [hdiag]; exact integrable_gaussianPDFReal _ _
  · simp_rw [hdiag]; exact integral_gaussianPDFReal_eq_one _ hs

lemma bh_prepared_integrable (V Va : ℝ) (hV : 0 < V) (r : Bool) (q t : ℝ) :
    Integrable (fun a => preparedKernel V r a q t) (normalLaw Va) := by
  have hc : ∀ x : ℝ, Continuous (fun a => squeezedWave V r a x) := by
    intro x
    cases r <;> (unfold squeezedWave; simp only [Bool.false_eq_true, if_false, if_true]; fun_prop)
  have hmeas : Continuous (fun a => preparedKernel V r a q t) := by
    unfold preparedKernel; exact (hc q).mul (hc t).star
  haveI : IsProbabilityMeasure (normalLaw Va) := by unfold normalLaw; infer_instance
  set C := (Real.sqrt (Real.sqrt (2 * Real.pi * (if r then V else 1 / V))))⁻¹
  refine (integrable_const (C * C)).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro a
  rw [preparedKernel, norm_mul, norm_star]
  exact mul_le_mul (bh_wave_norm_le V hV r a q) (bh_wave_norm_le V hV r a t) (norm_nonneg _)
    (by positivity)

lemma bh_thermal_density (V Va : ℝ) (hV : 1 ≤ V) (hVa : 0 ≤ Va) (hmod : Va + 1 / V = V) :
    IsContinuousDensityKernel volume (thermalPositionKernel V) := by
  have hV0 : 0 < V := by linarith
  have hVn : V.toNNReal ≠ 0 := by simpa using hV0
  have hdiag : ∀ x, (thermalPositionKernel V x x).re = gaussianPDFReal 0 V.toNNReal x := by
    intro x
    rw [gaussianPDFReal, Real.coe_toNNReal _ hV0.le, thermalPositionKernel]
    rw [show ((Real.sqrt (2 * Real.pi * V))⁻¹ : ℂ) = (((Real.sqrt (2 * Real.pi * V))⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold thermalPositionKernel; fun_prop
  · intro x y
    simp only [thermalPositionKernel, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 3; ring
  · intro s c
    have hK : ∀ x y, thermalPositionKernel V x y = ∫ a, preparedKernel V false a x y ∂normalLaw Va :=
      fun x y => (bh_avg_false V Va hV hVa hmod x y).symm
    have hsum : (∑ x ∈ s, ∑ y ∈ s, star (c x) * thermalPositionKernel V x y * c y) =
        ∫ a, ((Complex.normSq (∑ x ∈ s, star (c x) * squeezedWave V false a x) : ℝ) : ℂ)
          ∂normalLaw Va := by
      simp_rw [← bh_psd_rank_one]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl; intro x _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl; intro y _
          rw [hK, ← integral_const_mul, ← integral_mul_const]
          rfl
        · intro y _
          exact ((bh_prepared_integrable V Va hV0 false x y).const_mul _).mul_const _
      · intro x _
        exact integrable_finsetSum _ (fun y _ =>
          ((bh_prepared_integrable V Va hV0 false x y).const_mul _).mul_const _)
    rw [hsum, integral_complex_ofReal]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; exact integral_nonneg (fun _ => Complex.normSq_nonneg _)⟩
  · simp_rw [hdiag]; exact integrable_gaussianPDFReal _ _
  · simp_rw [hdiag]; exact integral_gaussianPDFReal_eq_one _ hVn

theorem solution (V Va : ℝ) (hV : 1 ≤ V) (hVa : 0 ≤ Va)
    (hmod : Va + 1 / V = V) :
    IsContinuousDensityKernel volume (thermalPositionKernel V) ∧
    (∀ r : Bool, averagedKernel V Va r = thermalPositionKernel V) ∧
    (∀ (r : Bool) (a : ℝ),
      Integrable (fun q => Complex.normSq (squeezedWave V r a q)) volume ∧
      (∫ q : ℝ, Complex.normSq (squeezedWave V r a q)) = 1 ∧
      IsContinuousDensityKernel volume (preparedKernel V r a)) ∧
    (∀ (r : Bool) (q t : ℝ),
      Integrable (fun a => preparedKernel V r a q t) (normalLaw Va)) := by
  have hV0 : 0 < V := by linarith
  refine ⟨bh_thermal_density V Va hV hVa hmod, ?_, ?_, ?_⟩
  · intro r
    funext q t
    cases r
    · exact bh_avg_false V Va hV hVa hmod q t
    · exact bh_avg_true V Va hV hVa hmod q t
  · intro r a
    have hs : (if r then V else 1 / V).toNNReal ≠ 0 := by
      have : 0 < (if r then V else 1 / V) := by split_ifs <;> positivity
      simpa using this
    refine ⟨?_, ?_, bh_prepared_density V hV0 r a⟩
    · simp_rw [bh_normSq V hV0 r a]; exact integrable_gaussianPDFReal _ _
    · simp_rw [bh_normSq V hV0 r a]; exact integral_gaussianPDFReal_eq_one _ hs
  · intro r q t
    exact bh_prepared_integrable V Va hV0 r q t

end
