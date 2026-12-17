-- Prove2me | solution 1 for InsiderDonations.eq_A4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:19:52.552604+00:00
-- url     : https://prove2.me/submissions/2a1be515-b7bd-4765-b811-745d014bf432

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model

open MeasureTheory ProbabilityTheory
open scoped NNReal

section EqA4Helpers

open InsiderDonations

private lemma lawV_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (lawV P) := by
  unfold lawV; infer_instance

private lemma lawU_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (lawU P) := by
  unfold lawU; infer_instance

private lemma lawψ_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (lawψ P) := by
  unfold lawψ; infer_instance

private lemma noiseLaw_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw
  have := lawU_isProb P
  have := lawψ_isProb P
  infer_instance

private lemma law_isProb {m n : ℕ} (P : Params m n) : IsProbabilityMeasure (law P) := by
  unfold law
  have := lawV_isProb P
  have := noiseLaw_isProb P
  infer_instance

/-- Under a product of i.i.d. `N(ψbar, σψ²)` laws, any linear combination `∑ i ∈ t, a i * (ψ i - ψbar)`
is `N(0, ∑ i ∈ t, a i ^ 2 * σψ²)`. -/
private lemma map_sum_centered_gaussian {m : ℕ} (ψbar : ℝ) (vψ : ℝ≥0) (a : Fin m → ℝ)
    (t : Finset (Fin m)) :
    (Measure.pi fun _ : Fin m => gaussianReal ψbar vψ).map
      (fun ψ : Fin m → ℝ => ∑ i ∈ t, a i * (ψ i - ψbar)) =
    gaussianReal 0 (∑ i ∈ t, NNReal.mk ((a i) ^ 2) (sq_nonneg _) * vψ) := by
  classical
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal ψbar vψ
  have : IsProbabilityMeasure μ := inferInstance
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    rw [Measure.map_const]
    simp [measure_univ]
  | insert i t hi ih =>
    have hfun : (fun ψ : Fin m → ℝ => ∑ k ∈ insert i t, a k * (ψ k - ψbar)) =
        (fun ψ : Fin m → ℝ => a i * (ψ i - ψbar)) +
        (fun ψ : Fin m → ℝ => ∑ k ∈ t, a k * (ψ k - ψbar)) := by
      ext ψ
      simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    have hcoord_indep : iIndepFun (fun (k : Fin m) (ψ : Fin m → ℝ) => ψ k) μ :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hdisj : Disjoint ({i} : Finset (Fin m)) t := Finset.disjoint_singleton_left.mpr hi
    have hfin_indep := hcoord_indep.indepFun_finset {i} t hdisj (fun k => measurable_pi_apply k)
    have hpair_indep :
        IndepFun (fun ψ : Fin m → ℝ => a i * (ψ i - ψbar))
                 (fun ψ : Fin m → ℝ => ∑ k ∈ t, a k * (ψ k - ψbar)) μ := by
      let g₁ : (({i} : Finset (Fin m)) → ℝ) → ℝ :=
        fun f => a i * (f ⟨i, Finset.mem_singleton_self i⟩ - ψbar)
      let g₂ : (t → ℝ) → ℝ := fun f => ∑ k : t, a k.1 * (f k - ψbar)
      have hg₁ : Measurable g₁ := by fun_prop
      have hg₂ : Measurable g₂ := by fun_prop
      have hcomp := hfin_indep.comp hg₁ hg₂
      convert hcomp using 1
      · ext ψ; rfl
      · ext ψ
        simp only [Function.comp_apply, g₂]
        exact (Finset.sum_coe_sort t (fun k => a k * (ψ k - ψbar))).symm
    have hX : μ.map (fun ψ : Fin m → ℝ => a i * (ψ i - ψbar)) =
        gaussianReal 0 (NNReal.mk ((a i) ^ 2) (sq_nonneg _) * vψ) := by
      have heval : μ.map (fun ψ : Fin m → ℝ => ψ i) = gaussianReal ψbar vψ :=
        (measurePreserving_eval (fun _ : Fin m => gaussianReal ψbar vψ) i).map_eq
      have h1 : (fun ψ : Fin m → ℝ => a i * (ψ i - ψbar)) =
          (fun x : ℝ => a i * x) ∘ (fun x : ℝ => x - ψbar) ∘ (fun ψ : Fin m → ℝ => ψ i) := by
        ext ψ; rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
          ← Measure.map_map (by fun_prop) (by fun_prop), heval,
          gaussianReal_map_sub_const, sub_self, gaussianReal_map_const_mul, mul_zero]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hpair_indep hX ih
    simpa only [zero_add] using hadd

/-- Pushforward of `noiseLaw P` along the centered noise `Z (u, ψ) = u + ∑ i, ω * dTaste i * (ψ i - ψbar)`. -/
private lemma map_noiseZ {m n : ℕ} (P : Params m n) (s : Profile m n) :
    (noiseLaw P).map (fun z : ℝ × (Fin m → ℝ) =>
      z.1 + ∑ i : Fin m, P.omega * s.dTaste i * (z.2 i - P.ψbar)) =
    gaussianReal 0
      ((P.σu ^ 2).toNNReal +
        ∑ i : Fin m, NNReal.mk ((P.omega * s.dTaste i) ^ 2) (sq_nonneg _) * (P.σψ ^ 2).toNNReal) := by
  let S : (Fin m → ℝ) → ℝ := fun ψ => ∑ i : Fin m, P.omega * s.dTaste i * (ψ i - P.ψbar)
  have hS : (Measure.pi fun _ : Fin m => lawψ P).map S =
      gaussianReal 0
        (∑ i : Fin m, NNReal.mk ((P.omega * s.dTaste i) ^ 2) (sq_nonneg _) * (P.σψ ^ 2).toNNReal) :=
    map_sum_centered_gaussian P.ψbar (P.σψ ^ 2).toNNReal (fun i => P.omega * s.dTaste i) Finset.univ
  have hmeasS : Measurable S := by fun_prop
  have hprod : (noiseLaw P).map (Prod.map id S) =
      (lawU P).prod ((Measure.pi fun _ : Fin m => lawψ P).map S) := by
    unfold noiseLaw
    have := lawU_isProb P
    have := lawψ_isProb P
    rw [← Measure.map_prod_map _ _ measurable_id hmeasS, Measure.map_id]
  have hfun : (fun z : ℝ × (Fin m → ℝ) =>
      z.1 + ∑ i : Fin m, P.omega * s.dTaste i * (z.2 i - P.ψbar)) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map id S := by
    ext z; rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (measurable_id.prodMap hmeasS), hprod, hS]
  change ((lawU P).prod (gaussianReal 0 _)).map (fun p : ℝ × ℝ => p.1 + p.2) = _
  unfold lawU
  rw [← Measure.conv, gaussianReal_conv_gaussianReal, zero_add]

/-- The variance parameter of the noise part equals `σu² + ω² ∑ i, (dTaste i)² σψ²`. -/
private lemma noiseVar_coe {m n : ℕ} (P : Params m n) (s : Profile m n) :
    (((P.σu ^ 2).toNNReal +
      ∑ i : Fin m, NNReal.mk ((P.omega * s.dTaste i) ^ 2) (sq_nonneg _) * (P.σψ ^ 2).toNNReal : ℝ≥0) : ℝ) =
    P.σu ^ 2 + P.omega ^ 2 * ∑ i : Fin m, s.dTaste i ^ 2 * P.σψ ^ 2 := by
  simp only [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal _ (sq_nonneg _)]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Pushforward of `law P` along `Φ ω = (ω.1 - vbar, Z ω.2)` is a product of two centered Gaussians. -/
private lemma map_phi_law {m n : ℕ} (P : Params m n) (s : Profile m n) :
    (law P).map (fun ω : Outcome m =>
      (ω.1 - P.vbar, ω.2.1 + ∑ i : Fin m, P.omega * s.dTaste i * (ω.2.2 i - P.ψbar))) =
    (gaussianReal 0 (P.σv ^ 2).toNNReal).prod
      (gaussianReal 0 ((P.σu ^ 2).toNNReal +
        ∑ i : Fin m, NNReal.mk ((P.omega * s.dTaste i) ^ 2) (sq_nonneg _) * (P.σψ ^ 2).toNNReal)) := by
  let f₁ : ℝ → ℝ := fun v => v - P.vbar
  let f₂ : ℝ × (Fin m → ℝ) → ℝ := fun z =>
    z.1 + ∑ i : Fin m, P.omega * s.dTaste i * (z.2 i - P.ψbar)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  unfold law
  have := lawV_isProb P
  have := noiseLaw_isProb P
  change ((lawV P).prod (noiseLaw P)).map (Prod.map f₁ f₂) = _
  rw [← Measure.map_prod_map _ _ hf₁ hf₂]
  congr 1
  · unfold lawV
    rw [gaussianReal_map_sub_const, sub_self]
  · exact map_noiseZ P s

/-- Integral of a function wrt `gaussianReal μ v` (`v ≠ 0`) as a Lebesgue integral with `gaussianPDFReal`. -/
private lemma integral_gaussianReal_eq_integral_pdf {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal μ v) = ∫ x, gaussianPDFReal μ v x * f x := by
  rw [gaussianReal_of_var_ne_zero μ hv,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF μ v)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  congr 1; funext x
  rw [toReal_gaussianPDF, smul_eq_mul]

/-- Completing the square for the 2D Gaussian exponent under shear `z = u - β x`. -/
private lemma gaussian_exponent_complete_sq {vX vZ β x u : ℝ} (hvX : 0 < vX) (hvZ : 0 < vZ) :
    -(x ^ 2) / (2 * vX) + -((u - β * x) ^ 2) / (2 * vZ) =
      -((β ^ 2 * vX + vZ) / (2 * vX * vZ)) * (x - (β * vX / (β ^ 2 * vX + vZ)) * u) ^ 2 +
        -(u ^ 2 / (2 * (β ^ 2 * vX + vZ))) := by
  have hV : 0 < β ^ 2 * vX + vZ := by positivity
  have hvX' : vX ≠ 0 := hvX.ne'
  have hvZ' : vZ ≠ 0 := hvZ.ne'
  have hV' : β ^ 2 * vX + vZ ≠ 0 := hV.ne'
  field_simp [hvX', hvZ', hV']
  ring

/-- Odd Gaussian integral vanishes: `∫ t, exp (-a * t ^ 2) * t = 0`. -/
private lemma integral_exp_neg_sq_mul_id (a : ℝ) :
    ∫ t : ℝ, Real.exp (-a * t ^ 2) * t = 0 := by
  have hneg : (∫ t : ℝ, Real.exp (-a * t ^ 2) * t) =
      ∫ t : ℝ, Real.exp (-a * (-t) ^ 2) * (-t) :=
    (MeasureTheory.integral_neg_eq_self (fun t : ℝ => Real.exp (-a * t ^ 2) * t) volume).symm
  have hflip : (∫ t : ℝ, Real.exp (-a * (-t) ^ 2) * (-t)) =
      -(∫ t : ℝ, Real.exp (-a * t ^ 2) * t) := by
    rw [← MeasureTheory.integral_neg]
    congr 1; funext t
    simp [mul_neg]
  linarith

/-- Key 2D Gaussian regression orthogonality: for `X ~ N(0, vX)` independent of `Z ~ N(0, vZ)`
with `vX, vZ > 0`, and `Y = β X + Z`, `X - (β vX / V) Y` has zero integral on every set `{Y ∈ B}`. -/
private lemma setIntegral_gaussian_residual_eq_zero {vX vZ : ℝ≥0} (hvX : vX ≠ 0) (hvZ : vZ ≠ 0)
    (β : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 vX).prod (gaussianReal 0 vZ)
    let V : ℝ := β ^ 2 * (vX : ℝ) + (vZ : ℝ)
    let k : ℝ := β * (vX : ℝ) / V
    ∫ p in (fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B, (p.1 - k * (β * p.1 + p.2)) ∂μ₂ = 0 := by
  intro μ₂ V k
  have hvX_pos : (0 : ℝ) < vX := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvX)
  have hvZ_pos : (0 : ℝ) < vZ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvZ)
  have hV_pos : 0 < V := by positivity
  let f : ℝ × ℝ → ℝ :=
    ((fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B).indicator (fun p => p.1 - k * (β * p.1 + p.2))
  have hpre_meas : MeasurableSet ((fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B) :=
    hB.preimage (by fun_prop)
  have hf_int : Integrable f μ₂ := by
    refine Integrable.indicator ?_ hpre_meas
    have h1 : Integrable (fun p : ℝ × ℝ => p.1) μ₂ := by
      have hX : Integrable (fun x : ℝ => x) (gaussianReal 0 vX) :=
        (memLp_id_gaussianReal (μ := 0) (v := vX) 1).integrable le_rfl
      exact hX.comp_fst (gaussianReal 0 vZ)
    have h2 : Integrable (fun p : ℝ × ℝ => p.2) μ₂ := by
      have hZ : Integrable (fun z : ℝ => z) (gaussianReal 0 vZ) :=
        (memLp_id_gaussianReal (μ := 0) (v := vZ) 1).integrable le_rfl
      exact hZ.comp_snd (gaussianReal 0 vX)
    exact h1.sub (((h1.const_mul β).add h2).const_mul k)
  rw [← MeasureTheory.integral_indicator hpre_meas]
  change ∫ p, f p ∂μ₂ = 0
  rw [MeasureTheory.integral_prod f hf_int]
  simp_rw [integral_gaussianReal_eq_integral_pdf hvZ, integral_gaussianReal_eq_integral_pdf hvX]
  simp_rw [← MeasureTheory.integral_const_mul]
  -- Shift `z ↦ u - β * x` in the inner integral
  let g : ℝ → ℝ → ℝ := fun x u =>
    gaussianPDFReal 0 vX x * (gaussianPDFReal 0 vZ (u - β * x) * f (x, u - β * x))
  have hshift : (∫ x : ℝ, ∫ z : ℝ,
      gaussianPDFReal 0 vX x * (gaussianPDFReal 0 vZ z * f (x, z))) =
      ∫ x : ℝ, ∫ u : ℝ, g x u := by
    congr 1 with x
    exact (MeasureTheory.integral_sub_right_eq_self
      (fun z => gaussianPDFReal 0 vX x * (gaussianPDFReal 0 vZ z * f (x, z))) (β * x)).symm
  rw [hshift]
  -- Verify `Function.uncurry g` is integrable on `volume.prod volume` to apply Fubini swap
  have hg_int : Integrable (Function.uncurry g) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff]
    · constructor
      · refine ae_of_all _ fun x => ?_
        have hfx : Integrable (fun z => f (x, z)) (gaussianReal 0 vZ) := by
          have hpre_x : MeasurableSet {z : ℝ | β * x + z ∈ B} :=
            hB.preimage (by fun_prop)
          have h1 : Integrable (fun z : ℝ => x - k * (β * x + z)) (gaussianReal 0 vZ) := by
            have hZ : Integrable (fun z : ℝ => z) (gaussianReal 0 vZ) :=
              (memLp_id_gaussianReal (μ := 0) (v := vZ) 1).integrable le_rfl
            exact (integrable_const x).sub (((integrable_const (β * x)).add hZ).const_mul k)
          exact h1.indicator hpre_x
        have hfx_vol : Integrable (fun z => gaussianPDFReal 0 vZ z * f (x, z)) volume := by
          rw [gaussianReal_of_var_ne_zero 0 hvZ,
              integrable_withDensity_iff (measurable_gaussianPDF 0 vZ)
                (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hfx
          simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hfx
        have hfx_mul := hfx_vol.const_mul (gaussianPDFReal 0 vX x)
        exact hfx_mul.comp_sub_right (β * x)
      · have hnorm_int : Integrable (fun x : ℝ => ∫ z : ℝ, ‖f (x, z)‖ ∂(gaussianReal 0 vZ))
            (gaussianReal 0 vX) := hf_int.norm.integral_prod_left
        have hnorm_vol : Integrable
            (fun x : ℝ => gaussianPDFReal 0 vX x * ∫ z : ℝ, ‖f (x, z)‖ ∂(gaussianReal 0 vZ)) volume := by
          rw [gaussianReal_of_var_ne_zero 0 hvX,
              integrable_withDensity_iff (measurable_gaussianPDF 0 vX)
                (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hnorm_int
          simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hnorm_int
        refine hnorm_vol.congr (ae_of_all _ fun x => ?_)
        dsimp only
        rw [integral_gaussianReal_eq_integral_pdf hvZ, ← MeasureTheory.integral_const_mul]
        rw [← MeasureTheory.integral_sub_right_eq_self _ (β * x)]
        congr 1; funext u
        have hpx : 0 ≤ gaussianPDFReal 0 vX x := gaussianPDFReal_nonneg 0 vX x
        have hpz : 0 ≤ gaussianPDFReal 0 vZ (u - β * x) := gaussianPDFReal_nonneg 0 vZ _
        simp only [g, Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hpx, abs_of_nonneg hpz]
    · have hf_meas : Measurable f := (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 - k * (β * p.1 + p.2)).indicator hpre_meas
      have hg_meas : Measurable (Function.uncurry g) := by
        change Measurable fun p : ℝ × ℝ =>
          gaussianPDFReal 0 vX p.1 * (gaussianPDFReal 0 vZ (p.2 - β * p.1) * f (p.1, p.2 - β * p.1))
        refine (measurable_gaussianPDFReal 0 vX |>.comp measurable_fst).mul ?_
        refine (measurable_gaussianPDFReal 0 vZ |>.comp (by fun_prop)).mul ?_
        exact hf_meas.comp (measurable_fst.prodMk (by fun_prop))
      exact hg_meas.aestronglyMeasurable
  rw [MeasureTheory.integral_integral_swap hg_int]
  -- Show the inner `x`-integral is 0 for every `u`
  refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ B
  · have hfg : ∀ x : ℝ, g x u =
        ((√(2 * Real.pi * (vX : ℝ)))⁻¹ * (√(2 * Real.pi * (vZ : ℝ)))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * V)))) *
        (Real.exp (-(V / (2 * (vX : ℝ) * (vZ : ℝ))) * (x - k * u) ^ 2) * (x - k * u)) := by
      intro x
      have hfu : f (x, u - β * x) = x - k * u := by
        simp only [f, Set.indicator, Set.mem_preimage, add_sub_cancel, hu, ↓reduceIte]
      rw [show g x u = gaussianPDFReal 0 vX x * (gaussianPDFReal 0 vZ (u - β * x) * f (x, u - β * x)) from rfl,
          hfu, gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [sub_zero]
      have hexp := gaussian_exponent_complete_sq hvX_pos hvZ_pos (β := β) (x := x) (u := u)
      calc
        (√(2 * Real.pi * ↑vX))⁻¹ * Real.exp (-x ^ 2 / (2 * ↑vX)) *
          ((√(2 * Real.pi * ↑vZ))⁻¹ * Real.exp (-(u - β * x) ^ 2 / (2 * ↑vZ)) * (x - k * u))
        _ = (√(2 * Real.pi * ↑vX))⁻¹ * (√(2 * Real.pi * ↑vZ))⁻¹ *
            (Real.exp (-x ^ 2 / (2 * ↑vX)) * Real.exp (-(u - β * x) ^ 2 / (2 * ↑vZ))) * (x - k * u) := by
          ring
        _ = (√(2 * Real.pi * ↑vX))⁻¹ * (√(2 * Real.pi * ↑vZ))⁻¹ *
            Real.exp (-x ^ 2 / (2 * ↑vX) + -(u - β * x) ^ 2 / (2 * ↑vZ)) * (x - k * u) := by
          rw [← Real.exp_add]
        _ = (√(2 * Real.pi * ↑vX))⁻¹ * (√(2 * Real.pi * ↑vZ))⁻¹ *
            Real.exp (-(V / (2 * ↑vX * ↑vZ)) * (x - k * u) ^ 2 + -(u ^ 2 / (2 * V))) * (x - k * u) := by
          rw [hexp]
        _ = ((√(2 * Real.pi * ↑vX))⁻¹ * (√(2 * Real.pi * ↑vZ))⁻¹ * Real.exp (-(u ^ 2 / (2 * V)))) *
            (Real.exp (-(V / (2 * ↑vX * ↑vZ)) * (x - k * u) ^ 2) * (x - k * u)) := by
          rw [Real.exp_add]; ring
    simp_rw [hfg]
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self
          (fun t : ℝ => Real.exp (-(V / (2 * (vX : ℝ) * (vZ : ℝ))) * t ^ 2) * t) (k * u),
        integral_exp_neg_sq_mul_id, mul_zero]
    rfl
  · refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    have hfu : f (x, u - β * x) = 0 := by
      simp only [f, Set.indicator, Set.mem_preimage, add_sub_cancel, hu, ↓reduceIte]
    simp only [g, hfu, mul_zero]
    rfl

end EqA4Helpers

open InsiderDonations

theorem solution {m n : ℕ} (P : Params m n) (hP : P.Standing) (s : Profile m n) :
    let y := orderFlow P s
    let β := ∑ j, s.xSlope j + P.omega * ∑ i, s.dSlope i
    let Ey := ∫ ω, y ω ∂(law P)
    let c := cov[fun ω => ω.1, y; law P]
    let V := Var[y; law P]
    Ey = ∑ j, s.xConst j + P.omega * ∑ i, (s.dConst i + s.dTaste i * P.ψbar) + β * P.vbar ∧
    c = β * P.σv ^ 2 ∧
    V = β ^ 2 * P.σv ^ 2 + P.σu ^ 2 + P.omega ^ 2 * ∑ i, s.dTaste i ^ 2 * P.σψ ^ 2 ∧
    (law P)[fun ω => ω.1 | MeasurableSpace.comap y inferInstance] =ᵐ[law P]
      (fun ω => P.vbar + c / V * (y ω - Ey)) ∧
    (MarketEfficient P s ↔ s.lam = -(c / V) ∧ s.α = P.vbar - c / V * Ey) := by
  intro y β Ey c V
  have : IsProbabilityMeasure (lawV P) := lawV_isProb P
  have : IsProbabilityMeasure (lawU P) := lawU_isProb P
  have : IsProbabilityMeasure (lawψ P) := lawψ_isProb P
  have : IsProbabilityMeasure (noiseLaw P) := noiseLaw_isProb P
  have : IsProbabilityMeasure (law P) := law_isProb P
  rcases hP with ⟨_, _, _, _, hσv, hσu, _, _, _, _, _, _⟩
  let Ey₀ : ℝ := ∑ j, s.xConst j + P.omega * ∑ i, (s.dConst i + s.dTaste i * P.ψbar) + β * P.vbar
  let vX : ℝ≥0 := (P.σv ^ 2).toNNReal
  let vZ : ℝ≥0 := (P.σu ^ 2).toNNReal +
    ∑ i : Fin m, NNReal.mk ((P.omega * s.dTaste i) ^ 2) (sq_nonneg _) * (P.σψ ^ 2).toNNReal
  let Φ : Outcome m → ℝ × ℝ := fun ω =>
    (ω.1 - P.vbar, ω.2.1 + ∑ i : Fin m, P.omega * s.dTaste i * (ω.2.2 i - P.ψbar))
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 vX).prod (gaussianReal 0 vZ)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΦ_map : (law P).map Φ = μ₂ := map_phi_law P s
  have hvX_coe : (vX : ℝ) = P.σv ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hvZ_coe : (vZ : ℝ) = P.σu ^ 2 + P.omega ^ 2 * ∑ i : Fin m, s.dTaste i ^ 2 * P.σψ ^ 2 :=
    noiseVar_coe P s
  have hvX_ne : vX ≠ 0 := by
    intro h
    have : (vX : ℝ) = 0 := by simp [h]
    rw [hvX_coe] at this
    nlinarith
  have hvZ_ne : vZ ≠ 0 := by
    intro h
    have : (vZ : ℝ) = 0 := by simp [h]
    rw [hvZ_coe] at this
    have hsum : 0 ≤ ∑ i : Fin m, s.dTaste i ^ 2 * P.σψ ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    nlinarith [sq_nonneg P.omega]
  -- Pointwise decomposition of `y` in terms of `Φ`
  have hy_eq : ∀ ω : Outcome m, y ω = Ey₀ + β * (Φ ω).1 + (Φ ω).2 := by
    intro ω
    simp only [y, orderFlow, donate, trade, Ey₀, β, Φ]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_add, mul_sub]
    have h2 : ∑ i : Fin m, P.omega * (s.dTaste i * P.ψbar) =
        ∑ i : Fin m, P.omega * s.dTaste i * P.ψbar :=
      Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : Fin m, P.omega * (s.dSlope i * ω.1) =
        ω.1 * ∑ i : Fin m, P.omega * s.dSlope i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : ∑ i : Fin m, P.omega * (s.dTaste i * ω.2.2 i) =
        ∑ i : Fin m, P.omega * s.dTaste i * ω.2.2 i :=
      Finset.sum_congr rfl fun i _ => by ring
    have h5 : ∑ j : Fin n, s.xSlope j * ω.1 = ω.1 * ∑ j : Fin n, s.xSlope j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h3, h4, h5]
    ring
  have hy_meas : Measurable y := by
    have : y = (fun p : ℝ × ℝ => Ey₀ + β * p.1 + p.2) ∘ Φ := funext hy_eq
    rw [this]; fun_prop
  -- Basic 2D Gaussian moments under `μ₂`
  have hp1_int : Integrable (fun p : ℝ × ℝ => p.1) μ₂ :=
    ((memLp_id_gaussianReal (μ := 0) (v := vX) 1).integrable le_rfl).comp_fst _
  have hp2_int : Integrable (fun p : ℝ × ℝ => p.2) μ₂ :=
    ((memLp_id_gaussianReal (μ := 0) (v := vZ) 1).integrable le_rfl).comp_snd _
  have hp1_sq_int : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ₂ := by
    have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 vX) :=
      memLp_id_gaussianReal (μ := 0) (v := vX) 2
    exact h2.integrable_sq.comp_fst _
  have hp2_sq_int : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ₂ := by
    have h2 : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 vZ) :=
      memLp_id_gaussianReal (μ := 0) (v := vZ) 2
    exact h2.integrable_sq.comp_snd _
  have hp12_int : Integrable (fun p : ℝ × ℝ => p.1 * p.2) μ₂ := by
    have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 vX) :=
      (memLp_id_gaussianReal (μ := 0) (v := vX) 1).integrable le_rfl
    have h2 : Integrable (fun z : ℝ => z) (gaussianReal 0 vZ) :=
      (memLp_id_gaussianReal (μ := 0) (v := vZ) 1).integrable le_rfl
    exact h1.mul_prod h2
  have hp1_mean : ∫ p, p.1 ∂μ₂ = 0 := by
    rw [MeasureTheory.integral_prod _ hp1_int]
    simp [integral_id_gaussianReal]
  have hp2_mean : ∫ p, p.2 ∂μ₂ = 0 := by
    rw [MeasureTheory.integral_prod _ hp2_int]
    simp [integral_id_gaussianReal]
  have hp1_sq_mean : ∫ p, p.1 ^ 2 ∂μ₂ = P.σv ^ 2 := by
    rw [MeasureTheory.integral_prod _ hp1_sq_int]
    simp only [integral_const, probReal_univ, one_smul]
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := vX)
    rw [variance_eq_integral (by fun_prop)] at hvar
    simp only [integral_id_gaussianReal, sub_zero] at hvar
    rw [hvar, hvX_coe]
  have hp2_sq_mean : ∫ p, p.2 ^ 2 ∂μ₂ = (vZ : ℝ) := by
    rw [MeasureTheory.integral_prod _ hp2_sq_int]
    simp only [integral_const, probReal_univ, one_smul]
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := vZ)
    rw [variance_eq_integral (by fun_prop)] at hvar
    simp only [integral_id_gaussianReal, sub_zero] at hvar
    exact hvar
  have hp12_mean : ∫ p, p.1 * p.2 ∂μ₂ = 0 := by
    rw [MeasureTheory.integral_prod _ hp12_int]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, x * y ∂(gaussianReal 0 vZ) = 0 := fun x => by
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    simp [hinner]
  -- 1. Mean of `y`
  have hEy : Ey = Ey₀ := by
    change ∫ ω, y ω ∂(law P) = Ey₀
    have hmap := integral_map (μ := law P) hΦ_meas.aemeasurable
      (f := fun p : ℝ × ℝ => Ey₀ + β * p.1 + p.2) (by fun_prop)
    rw [hΦ_map] at hmap
    have hrew : ∫ ω, y ω ∂(law P) = ∫ ω, (Ey₀ + β * (Φ ω).1 + (Φ ω).2) ∂(law P) :=
      integral_congr_ae (ae_of_all _ hy_eq)
    rw [hrew, ← hmap]
    have hadd1 : Integrable (fun p : ℝ × ℝ => Ey₀ + β * p.1) μ₂ :=
      (integrable_const Ey₀).add (hp1_int.const_mul β)
    rw [integral_add hadd1 hp2_int,
        integral_add (integrable_const Ey₀) (hp1_int.const_mul β),
        integral_const_mul, hp1_mean, hp2_mean]
    simp
  -- Mean of `v`
  have hEv : ∫ ω, ω.1 ∂(law P) = P.vbar := by
    have hmap := integral_map (μ := law P) hΦ_meas.aemeasurable
      (f := fun p : ℝ × ℝ => P.vbar + p.1) (by fun_prop)
    rw [hΦ_map] at hmap
    have hrew : ∫ ω, ω.1 ∂(law P) = ∫ ω, (P.vbar + (Φ ω).1) ∂(law P) :=
      integral_congr_ae (ae_of_all _ fun ω => by simp [Φ])
    rw [hrew, ← hmap, integral_add (integrable_const P.vbar) hp1_int, hp1_mean]
    simp
  -- 2. Covariance `cov(v, y)`
  have hc : c = β * P.σv ^ 2 := by
    change cov[fun ω => ω.1, y; law P] = β * P.σv ^ 2
    unfold covariance
    rw [hEv, show ∫ ω, y ω ∂(law P) = Ey₀ from hEy]
    have hmap := integral_map (μ := law P) hΦ_meas.aemeasurable
      (f := fun p : ℝ × ℝ => p.1 * (β * p.1 + p.2)) (by fun_prop)
    rw [hΦ_map] at hmap
    have hrew : ∫ ω, (ω.1 - P.vbar) * (y ω - Ey₀) ∂(law P) =
        ∫ ω, (Φ ω).1 * (β * (Φ ω).1 + (Φ ω).2) ∂(law P) :=
      integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [hy_eq ω]; simp only [Φ]; ring)
    rw [hrew, ← hmap]
    have hrew2 : (fun p : ℝ × ℝ => p.1 * (β * p.1 + p.2)) =
        (fun p : ℝ × ℝ => β * p.1 ^ 2 + p.1 * p.2) := by
      ext p; ring
    rw [hrew2, integral_add (hp1_sq_int.const_mul β) hp12_int,
        integral_const_mul, hp1_sq_mean, hp12_mean, add_zero]
  -- 3. Variance `Var[y]`
  have hV : V = β ^ 2 * P.σv ^ 2 + P.σu ^ 2 + P.omega ^ 2 * ∑ i, s.dTaste i ^ 2 * P.σψ ^ 2 := by
    change Var[y; law P] = _
    rw [variance_eq_integral hy_meas.aemeasurable, show ∫ ω, y ω ∂(law P) = Ey₀ from hEy]
    have hmap := integral_map (μ := law P) hΦ_meas.aemeasurable
      (f := fun p : ℝ × ℝ => (β * p.1 + p.2) ^ 2) (by fun_prop)
    rw [hΦ_map] at hmap
    have hrew : ∫ ω, (y ω - Ey₀) ^ 2 ∂(law P) =
        ∫ ω, (β * (Φ ω).1 + (Φ ω).2) ^ 2 ∂(law P) :=
      integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [hy_eq ω]; ring)
    rw [hrew, ← hmap]
    have hrew2 : (fun p : ℝ × ℝ => (β * p.1 + p.2) ^ 2) =
        (fun p : ℝ × ℝ => (β ^ 2 * p.1 ^ 2 + 2 * β * (p.1 * p.2)) + p.2 ^ 2) := by
      ext p; ring
    have hadd1 : Integrable (fun p : ℝ × ℝ => β ^ 2 * p.1 ^ 2 + 2 * β * (p.1 * p.2)) μ₂ :=
      (hp1_sq_int.const_mul (β ^ 2)).add (hp12_int.const_mul (2 * β))
    rw [hrew2,
        integral_add hadd1 hp2_sq_int,
        integral_add (hp1_sq_int.const_mul (β ^ 2)) (hp12_int.const_mul (2 * β)),
        integral_const_mul, integral_const_mul, hp1_sq_mean, hp12_mean, hp2_sq_mean, hvZ_coe]
    ring
  have hV_pos : 0 < V := by
    rw [hV]
    have hsum : 0 ≤ ∑ i : Fin m, s.dTaste i ^ 2 * P.σψ ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    nlinarith [sq_nonneg β, sq_nonneg P.σv, sq_nonneg P.omega]
  -- 4. Conditional expectation `E[v | y]`
  have hcond : (law P)[fun ω => ω.1 | MeasurableSpace.comap y inferInstance] =ᵐ[law P]
      (fun ω => P.vbar + c / V * (y ω - Ey)) := by
    have hmY : MeasurableSpace.comap y inferInstance ≤
        (inferInstance : MeasurableSpace (Outcome m)) := hy_meas.comap_le
    let g : Outcome m → ℝ := fun ω => P.vbar + c / V * (y ω - Ey)
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] g := by
      have hcomp : Measurable[MeasurableSpace.comap y inferInstance] g :=
        (by fun_prop : Measurable fun r : ℝ => P.vbar + c / V * (r - Ey)).comp
          (comap_measurable y)
      exact hcomp.stronglyMeasurable
    have hg_int : Integrable g (law P) := by
      have hrew : g = (fun p : ℝ × ℝ => P.vbar + c / V * (β * p.1 + p.2)) ∘ Φ := by
        ext ω; simp only [g, Function.comp_apply, hy_eq ω, hEy]; ring
      rw [hrew]
      refine (integrable_map_measure (by fun_prop) hΦ_meas.aemeasurable).mp ?_
      rw [hΦ_map]
      exact (integrable_const P.vbar).add (((hp1_int.const_mul β).add hp2_int).const_mul (c / V))
    have hv_int : Integrable (fun ω : Outcome m => ω.1) (law P) := by
      have hrew : (fun ω : Outcome m => ω.1) = (fun p : ℝ × ℝ => P.vbar + p.1) ∘ Φ := by
        ext ω; simp [Φ]
      rw [hrew]
      refine (integrable_map_measure (by fun_prop) hΦ_meas.aemeasurable).mp ?_
      rw [hΦ_map]
      exact (integrable_const P.vbar).add hp1_int
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmY hv_int
      (fun _ _ _ => hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
    intro A hA _
    rcases hA with ⟨B, hB, rfl⟩
    -- Goal: `∫ ω in y ⁻¹' B, g ω ∂(law P) = ∫ ω in y ⁻¹' B, ω.1 ∂(law P)`
    suffices hdiff : ∫ ω in y ⁻¹' B, (ω.1 - g ω) ∂(law P) = 0 by
      rw [integral_sub hv_int.integrableOn hg_int.integrableOn] at hdiff
      linarith
    let B' : Set ℝ := (fun t : ℝ => Ey₀ + t) ⁻¹' B
    have hB' : MeasurableSet B' := hB.preimage (by fun_prop)
    have hpre : y ⁻¹' B = Φ ⁻¹' ((fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B') := by
      ext ω
      simp only [Set.mem_preimage, B', hy_eq ω, add_assoc]
    have hsub_eq : ∀ ω : Outcome m, ω.1 - g ω =
        (Φ ω).1 - (β * (vX : ℝ) / (β ^ 2 * (vX : ℝ) + (vZ : ℝ))) * (β * (Φ ω).1 + (Φ ω).2) := by
      intro ω
      have hV_eq : V = β ^ 2 * (vX : ℝ) + (vZ : ℝ) := by rw [hV, hvX_coe, hvZ_coe]; ring
      have hc_eq : c = β * (vX : ℝ) := by rw [hc, hvX_coe]
      simp only [g, hy_eq ω, hEy, hV_eq, hc_eq, Φ]
      ring
    simp_rw [hsub_eq]
    rw [hpre]
    have hset : ∫ ω in Φ ⁻¹' ((fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B'),
        ((Φ ω).1 - (β * (vX : ℝ) / (β ^ 2 * (vX : ℝ) + (vZ : ℝ))) * (β * (Φ ω).1 + (Φ ω).2)) ∂(law P) =
        ∫ p in (fun p : ℝ × ℝ => β * p.1 + p.2) ⁻¹' B',
          (p.1 - (β * (vX : ℝ) / (β ^ 2 * (vX : ℝ) + (vZ : ℝ))) * (β * p.1 + p.2)) ∂((law P).map Φ) := by
      symm
      exact MeasureTheory.setIntegral_map (hB'.preimage (by fun_prop))
        (by fun_prop) hΦ_meas.aemeasurable
    rw [hset, hΦ_map]
    exact setIntegral_gaussian_residual_eq_zero hvX_ne hvZ_ne β hB'
  -- 5. Characterization of `MarketEfficient`
  have hME : MarketEfficient P s ↔ s.lam = -(c / V) ∧ s.α = P.vbar - c / V * Ey := by
    constructor
    · intro h
      have hae : (fun ω => price s (y ω)) =ᵐ[law P] (fun ω => P.vbar + c / V * (y ω - Ey)) :=
        h.trans hcond
      let a : ℝ := s.α - (P.vbar - c / V * Ey)
      let b : ℝ := -(s.lam + c / V)
      have hae0 : (fun ω => a + b * y ω) =ᵐ[law P] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with ω hω
        simp only [price, a, b] at hω ⊢
        linarith
      have hvar0 : Var[fun ω => a + b * y ω; law P] = 0 := by
        rw [variance_congr hae0]
        simp [variance_eq_integral]
      have hvar_eq : Var[fun ω => a + b * y ω; law P] = b ^ 2 * V := by
        rw [variance_const_add (hy_meas.const_mul b).aestronglyMeasurable, variance_const_mul]
      rw [hvar_eq] at hvar0
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp hvar0 with h1 | h2
        · exact sq_eq_zero_iff.mp h1
        · linarith
      have hlam : s.lam = -(c / V) := by dsimp only [b] at hb0; linarith
      have hae_a : (fun _ : Outcome m => a) =ᵐ[law P] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae0] with ω hω
        rw [hb0, zero_mul, add_zero] at hω
        exact hω
      have ha0 : a = 0 := by
        have hne : (law P) Set.univ ≠ 0 := by simp [measure_univ]
        rcases (Filter.Eventually.exists hae_a) with ⟨_, hω⟩
        exact hω
      have hα : s.α = P.vbar - c / V * Ey := by dsimp only [a] at ha0; linarith
      exact ⟨hlam, hα⟩
    · rintro ⟨hlam, hα⟩
      refine Filter.EventuallyEq.trans ?_ hcond.symm
      refine ae_of_all _ fun ω => ?_
      simp only [price, hlam, hα]
      ring
  exact ⟨hEy, hc, hV, hcond, hME⟩
