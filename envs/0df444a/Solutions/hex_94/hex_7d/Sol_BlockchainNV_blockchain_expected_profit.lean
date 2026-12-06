-- Prove2me | solution 1 for BlockchainNV.blockchain_expected_profit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:20:39.374117+00:00
-- url     : https://prove2.me/submissions/28664bbc-08e4-4c8f-9d51-0c7f40e0df0f

import Mathlib
import Definitions.hex_7c.hex_7a.Def_BlockchainNV_Params
import Definitions.hex_55.hex_f3.Def_BlockchainNV_IsModel
import Definitions.hex_67.hex_db.Def_BlockchainNV_condExpProfit
import Definitions.hex_58.hex_d0.Def_BlockchainNV_PiStar

open MeasureTheory ProbabilityTheory Filter Set

/-! Proof outline. `conditional_optimal_profit_aux` (the accepted proof of the milestone
`conditional_optimal_profit`, copied in) gives `Π*(x) = (p − w)(λ + βx) − (p − s)σφ(z*)` for
every `x`. So `E[Π*(X)]` is the expectation of an affine function of `X ∼ N(µ_X, σ_X²)`;
pushing forward along `X` and using `∫ y dN(µ_X, σ_X²) = µ_X` gives the formula. -/

namespace BlockchainNV
lemma gaussian_toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  simp [Real.toNNReal_eq_zero, hσ.ne']

lemma gaussian_coe_toNNReal_sq (σ : ℝ) : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg σ)

/-- `σ f_Y(y) = φ((y − μ)/σ)` for `Y ∼ N(μ, σ²)`. -/
lemma gaussianPDFReal_sq_eq {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    σ * gaussianPDFReal μ (σ ^ 2).toNNReal y = gaussianPDFReal 0 1 ((y - μ) / σ) := by
  simp only [gaussianPDFReal, gaussian_coe_toNNReal_sq, NNReal.coe_one, mul_one, sub_zero]
  have h1 : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have h2 : -(y - μ) ^ 2 / (2 * σ ^ 2) = -((y - μ) / σ) ^ 2 / 2 := by
    field_simp
  rw [h1, h2, mul_inv]
  field_simp

/-- `d/dy [−σ² f_Y(y)] = (y − μ) f_Y(y)`. -/
lemma hasDerivAt_neg_sq_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    HasDerivAt (fun y => -σ ^ 2 * gaussianPDFReal μ (σ ^ 2).toNNReal y)
      ((y - μ) * gaussianPDFReal μ (σ ^ 2).toNNReal y) y := by
  simp only [gaussianPDFReal, gaussian_coe_toNNReal_sq]
  have hin : HasDerivAt (fun y : ℝ => -(y - μ) ^ 2 / (2 * σ ^ 2))
      (-(2 * (y - μ)) / (2 * σ ^ 2)) y := by
    have := ((hasDerivAt_id y).sub_const μ).pow 2
    simpa using (this.neg).div_const (2 * σ ^ 2)
  have := (hin.exp.const_mul (√(2 * Real.pi * σ ^ 2))⁻¹).const_mul (-σ ^ 2)
  refine this.congr_deriv ?_
  have : σ ^ 2 ≠ 0 := by positivity
  field_simp

lemma integrable_mul_gaussianPDFReal (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Integrable (fun y => y * gaussianPDFReal μ v y) := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simpa [toReal_gaussianPDF, mul_comm] using hi

/-- `∫_{−∞}^t f_Y = Φ((t − μ)/σ)`. -/
lemma setIntegral_Iic_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ y in Iic t, gaussianPDFReal μ (σ ^ 2).toNNReal y =
      cdf (gaussianReal 0 1) ((t - μ) / σ) := by
  have hv := gaussian_toNNReal_sq_ne_zero hσ
  have hmap : (gaussianReal 0 1).map (fun u => σ * u + μ) = gaussianReal μ (σ ^ 2).toNNReal := by
    rw [show (fun u => σ * u + μ) = (· + μ) ∘ (σ * ·) from rfl,
      ← Measure.map_map (measurable_add_const μ) (measurable_const_mul σ),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [sq_nonneg]
  have hpre : (fun u => σ * u + μ) ⁻¹' Iic t = Iic ((t - μ) / σ) := by
    ext u
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [cdf_eq_real, ← hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hmap,
    measureReal_def, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg _ _ _

/-- `∫_{−∞}^t y f_Y(y) dy = −σφ((t − μ)/σ) + μΦ((t − μ)/σ)`. -/
lemma setIntegral_Iic_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ y in Iic t, y * gaussianPDFReal μ (σ ^ 2).toNNReal y =
      -σ * gaussianPDFReal 0 1 ((t - μ) / σ) + μ * cdf (gaussianReal 0 1) ((t - μ) / σ) := by
  have hv := gaussian_toNNReal_sq_ne_zero hσ
  set f := gaussianPDFReal μ (σ ^ 2).toNNReal with hf
  have hfi : Integrable f := integrable_gaussianPDFReal _ _
  have hyf : Integrable (fun y => y * f y) := integrable_mul_gaussianPDFReal μ hv
  have hdi : Integrable (fun y => (y - μ) * f y) := by
    refine (hyf.sub (hfi.const_mul μ)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hd := fun y (_ : y ∈ Iic t) => hasDerivAt_neg_sq_mul_gaussianPDFReal (μ := μ) hσ y
  have htend : Tendsto (fun y => -σ ^ 2 * f y) atBot (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic hd hdi.integrableOn
      (hfi.const_mul _).integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hd hdi.integrableOn htend
  have hsplit : ∫ y in Iic t, y * f y =
      (∫ y in Iic t, (y - μ) * f y) + μ * ∫ y in Iic t, f y := by
    rw [← integral_const_mul, ← integral_add hdi.integrableOn (hfi.const_mul μ).integrableOn]
    congr 1; ext y; ring
  rw [hsplit, hftc, setIntegral_Iic_gaussianPDFReal hσ, ← gaussianPDFReal_sq_eq hσ]
  ring

/-- `∫_t^∞ f_Y = 1 − Φ((t − μ)/σ)`. -/
lemma setIntegral_Ioi_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ y in Ioi t, gaussianPDFReal μ (σ ^ 2).toNNReal y =
      1 - cdf (gaussianReal 0 1) ((t - μ) / σ) := by
  have hfi := integrable_gaussianPDFReal μ (σ ^ 2).toNNReal
  have := intervalIntegral.integral_Iic_add_Ioi (b := t) hfi.integrableOn hfi.integrableOn
  rw [integral_gaussianPDFReal_eq_one _ (gaussian_toNNReal_sq_ne_zero hσ),
    setIntegral_Iic_gaussianPDFReal hσ] at this
  linarith

/-- `E[g(Y)] = ∫ g f_Y` for `Y ∼ N(μ, σ²)`. -/
lemma integral_gaussianReal_sq_eq {μ σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ y, g y ∂gaussianReal μ (σ ^ 2).toNNReal =
      ∫ y, g y * gaussianPDFReal μ (σ ^ 2).toNNReal y := by
  rw [integral_gaussianReal_eq_integral_smul (gaussian_toNNReal_sq_ne_zero hσ)]
  simp [mul_comm]


/-- `E[min{Y, t}] = t − σφ((t − μ)/σ) + (μ − t)Φ((t − μ)/σ)` for `Y ∼ N(μ, σ²)` (Lemma EC.1). -/
lemma integral_min_gaussianReal (μ σ t : ℝ) (hσ : 0 < σ) :
    ∫ y, min y t ∂gaussianReal μ (σ ^ 2).toNNReal =
      t - σ * gaussianPDFReal 0 1 ((t - μ) / σ) +
        (μ - t) * cdf (gaussianReal 0 1) ((t - μ) / σ) := by
  have hv := gaussian_toNNReal_sq_ne_zero hσ
  set f := gaussianPDFReal μ (σ ^ 2).toNNReal with hf
  have hfi : Integrable f := integrable_gaussianPDFReal _ _
  have hyf : Integrable (fun y => y * f y) := integrable_mul_gaussianPDFReal μ hv
  have hmi : Integrable (fun y => min y t * f y) := by
    refine (hyf.norm.add (hfi.const_mul t).norm).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((measurable_id.min measurable_const).mul
        (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
    · have hf0 : 0 ≤ f y := gaussianPDFReal_nonneg _ _ _
      simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg hf0]
      have : |min y t| ≤ |y| + |t| := by
        rcases min_choice y t with h | h <;> rw [h] <;> linarith [abs_nonneg y, abs_nonneg t]
      nlinarith
  rw [integral_gaussianReal_sq_eq hσ, ← intervalIntegral.integral_Iic_add_Ioi
    hmi.integrableOn hmi.integrableOn]
  have h1 : ∫ y in Iic t, min y t * f y = ∫ y in Iic t, y * f y :=
    setIntegral_congr_fun measurableSet_Iic fun y hy => by
      simp [min_eq_left (show y ≤ t from hy)]
  have h2 : ∫ y in Ioi t, min y t * f y = ∫ y in Ioi t, t * f y :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy => by
      simp [min_eq_right (le_of_lt (show t < y from hy))]
  rw [h1, h2, integral_const_mul, setIntegral_Iic_mul_gaussianPDFReal hσ,
    setIntegral_Ioi_gaussianPDFReal hσ]
  ring

lemma profit_eq (p w s q d : ℝ) : profit p w s q d = (p - s) * min d q + (s - w) * q := by
  unfold profit
  rcases le_total q d with h | h
  · rw [min_eq_left h, min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, min_eq_left h, max_eq_left (by linarith)]; ring

end BlockchainNV
open BlockchainNV in
theorem BlockchainNV.conditional_optimal_profit_aux (θ : Params) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → ℝ} (hM : IsModel θ P X ε) (z : ℝ)
    (hz : cdf (gaussianReal 0 1) z = (θ.p - θ.w) / (θ.p - θ.s)) (x : ℝ) :
    IsGreatest (Set.range (condExpProfit θ P ε x))
        ((θ.p - θ.w) * (θ.lam + θ.beta * x) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z) ∧
      PiStar θ P ε x =
        (θ.p - θ.w) * (θ.lam + θ.beta * x) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z := by
  set a := θ.lam + θ.beta * x with ha
  set qs := a + θ.sigma * z with hqs
  have hσ := θ.sigma_pos
  have hps : 0 < θ.p - θ.s := by linarith [θ.w_lt_p, θ.s_lt_w]
  have hv := gaussian_toNNReal_sq_ne_zero hσ
  have hD := gaussianReal_const_add hM.2.1 a
  rw [zero_add] at hD
  set N := gaussianReal a (θ.sigma ^ 2).toNNReal with hN
  have hyi : Integrable (fun y : ℝ => y) N := (memLp_id_gaussianReal 1).integrable le_rfl
  have hmin : ∀ q : ℝ, Integrable (fun y : ℝ => min y q) N := fun q =>
    hyi.inf (integrable_const q)
  set Em : ℝ → ℝ := fun q => ∫ y, min y q ∂N with hEm
  have hprof : ∀ q, condExpProfit θ P ε x q = (θ.p - θ.s) * Em q + (θ.s - θ.w) * q := by
    intro q
    have h := hD.integral_comp (f := fun y => profit θ.p θ.w θ.s q y)
      (by simp only [profit]; fun_prop)
    simp only [Function.comp_def] at h
    rw [condExpProfit, h]
    simp only [profit_eq]
    rw [integral_add ((hmin q).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hcdf : N.real (Iic qs) = (θ.p - θ.w) / (θ.p - θ.s) := by
    rw [measureReal_def, hN, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg _ _ _),
      setIntegral_Iic_gaussianPDFReal hσ]
    rw [← hz]; congr 1; rw [hqs]; field_simp; ring
  have hkey : ∀ q, Em q - Em qs ≤ (q - qs) * (1 - (θ.p - θ.w) / (θ.p - θ.s)) := by
    intro q
    have hle : ∫ y, (min y q - min y qs) ∂N ≤ ∫ y, (Ioi qs).indicator (fun _ => q - qs) y ∂N := by
      refine integral_mono ((hmin q).sub (hmin qs))
        ((integrable_const _).indicator measurableSet_Ioi) fun y => ?_
      by_cases hy : y ∈ Ioi qs
      · rw [indicator_of_mem hy]
        have : qs < y := hy
        rw [min_eq_right this.le]; linarith [min_le_right y q]
      · rw [indicator_of_notMem hy]
        have : y ≤ qs := not_lt.mp hy
        rw [min_eq_left this]; linarith [min_le_left y q]
    rw [integral_sub (hmin q) (hmin qs), integral_indicator_const _ measurableSet_Ioi,
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hcdf, smul_eq_mul] at hle
    simpa [hEm, mul_comm] using hle
  have hr : (θ.p - θ.s) * (1 - (θ.p - θ.w) / (θ.p - θ.s)) = θ.w - θ.s := by
    field_simp; ring
  have hval : condExpProfit θ P ε x qs =
      (θ.p - θ.w) * (θ.lam + θ.beta * x) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z := by
    rw [hprof, hEm]
    simp only
    rw [integral_min_gaussianReal a θ.sigma qs hσ]
    have hz' : (qs - a) / θ.sigma = z := by rw [hqs]; field_simp; ring
    rw [hz', hz, hqs]
    field_simp
    ring
  have hgreat : IsGreatest (Set.range (condExpProfit θ P ε x))
      ((θ.p - θ.w) * (θ.lam + θ.beta * x) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z) := by
    refine ⟨⟨qs, hval⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    rw [← hval, hprof, hprof]
    have := mul_le_mul_of_nonneg_left (hkey q) hps.le
    have h2 : (θ.p - θ.s) * ((q - qs) * (1 - (θ.p - θ.w) / (θ.p - θ.s))) =
        (q - qs) * (θ.w - θ.s) := by rw [← hr]; ring
    linarith
  exact ⟨hgreat, hgreat.csSup_eq⟩

open BlockchainNV in
theorem solution (θ : Params) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → ℝ} (hM : IsModel θ P X ε) (z : ℝ)
    (hz : cdf (gaussianReal 0 1) z = (θ.p - θ.w) / (θ.p - θ.s)) :
    ∫ ω, PiStar θ P ε (X ω) ∂P =
      (θ.p - θ.w) * (θ.lam + θ.beta * θ.muX) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z := by
  have h : ∀ x, PiStar θ P ε x = (θ.p - θ.w) * (θ.lam + θ.beta * x) -
      (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z := fun x =>
    (conditional_optimal_profit_aux θ hM z hz x).2
  have hX := hM.1.integral_comp (f := fun x => (θ.p - θ.w) * (θ.lam + θ.beta * x) -
      (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z) (by fun_prop)
  simp only [Function.comp_def] at hX
  simp_rw [h]
  rw [hX]
  have hyi : Integrable (fun y : ℝ => y) (gaussianReal θ.muX (θ.sigmaX ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hf : (fun x : ℝ => (θ.p - θ.w) * (θ.lam + θ.beta * x) -
      (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z) = fun x => ((θ.p - θ.w) * θ.lam -
      (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z) + ((θ.p - θ.w) * θ.beta) * x := by
    funext x; ring
  rw [hf, integral_add (integrable_const _) (hyi.const_mul _), integral_const_mul,
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
  ring
