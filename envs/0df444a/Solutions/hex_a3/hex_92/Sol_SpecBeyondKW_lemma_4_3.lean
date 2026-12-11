-- Prove2me | solution 1 for SpecBeyondKW.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:57:06.789858+00:00
-- url     : https://prove2.me/submissions/0dec7862-ac98-4801-af2b-9695fcf31c10

import Definitions.hex_19.hex_69.Def_SpecBeyondKW_ZVariable
import Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments

noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory ProbabilityTheory MixedCloning.Optimal Set Equiv
open scoped Matrix ComplexConjugate ComplexOrder ENNReal

namespace SpecBeyondKW

private theorem gamma_laplace (m : ℕ) (r b : ℝ) (hm : 0 < m) (hr : 0 < r)
    (hb : b < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * x)) ∂gammaMeasure m r =
      ENNReal.ofReal ((r / (r - b)) ^ m) := by
  have hrate : 0 < r - b := sub_pos.mpr hb
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (show Measurable (gammaPDF m r) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (by fun_prop)]
  have h (x : ℝ) : gammaPDF m r x * ENNReal.ofReal (Real.exp (b * x)) =
      ENNReal.ofReal ((r / (r - b)) ^ m) * gammaPDF m (r - b) x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc (r ^ (m : ℝ) / Real.Gamma m * x ^ ((m : ℝ) - 1)), ← Real.exp_add, show -(r * x) + b * x = -((r - b) * x) by ring,
        Real.rpow_natCast, Real.rpow_natCast, div_pow]
      field_simp
    · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul, mul_zero]
  change (∫⁻ x, gammaPDF m r x * ENNReal.ofReal (Real.exp (b * x))) = _
  simp_rw [h]
  rw [lintegral_const_mul _ (show Measurable (gammaPDF m (r - b)) from (measurable_gammaPDFReal _ _).ennreal_ofReal), lintegral_gammaPDF_eq_one hm' hrate, mul_one]



private abbrev E (ι : Type) := EuclideanSpace ℂ ι

private theorem unitary_column_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : E ι) (hx : ‖x‖ = 1) :
    ∃ U : Matrix.unitaryGroup ι ℂ, (U : Matrix ι ι ℂ) *ᵥ Pi.single j 1 = x := by
  let v : ι → E ι := fun _ => x
  have hv : Orthonormal ℂ (Set.domRestrict {i | i = j} v) := by
    rw [orthonormal_iff_ite]
    intro i k
    have h : i = k := Subtype.ext (i.property.trans k.property.symm)
    subst k
    change inner ℂ x x = _
    split_ifs with heq
    · simp [inner_self_eq_norm_sq_to_K, hx]
    · exact (heq rfl).elim
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (E ι) = Fintype.card ι)
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, ?_⟩
  rw [Matrix.mulVec_single_one]
  have hbj : b j = x := hb j rfl
  funext i
  change b j i = x i
  rw [hbj]

private def unitaryIso {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : E ι ≃ₗᵢ[ℂ] E ι := by
  let T : E ι →ₗ[ℂ] E ι := (U : Matrix ι ι ℂ).toEuclideanLin
  let S : E ι →ₗ[ℂ] E ι := (star (U : Matrix ι ι ℂ)).toEuclideanLin
  have hT (x : E ι) : ⇑(T x) = (U : Matrix ι ι ℂ) *ᵥ x := rfl
  have hS (x : E ι) : ⇑(S x) = star (U : Matrix ι ι ℂ) *ᵥ x := rfl
  refine { toLinearEquiv := LinearEquiv.ofLinearMap T S ?_ ?_, norm_map' := ?_ }
  · ext x i
    change (T (S x)) i = x i
    rw [show (T (S x)) i = (((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) *ᵥ x) i by
      simp only [← mulVec_mulVec, ← hS, ← hT], ← Unitary.coe_star, Unitary.coe_mul_star_self U, one_mulVec]
  · ext x i
    change (S (T x)) i = x i
    rw [show (S (T x)) i = ((star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *ᵥ x) i by
      simp only [← mulVec_mulVec, ← hS, ← hT], show star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 from Unitary.coe_star_mul_self U, one_mulVec]
  · intro x
    have hinner : inner ℂ (T x) (T x) = inner ℂ x x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, hT, Matrix.star_mulVec]
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
      change star x.ofLp ⬝ᵥ ((star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *ᵥ x) = _
      rw [show star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 from Unitary.coe_star_mul_self U, one_mulVec, dotProduct_comm]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    change ((‖T x‖ : ℝ) : ℂ)^2 = ((‖x‖ : ℝ) : ℂ)^2 at hinner
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner

private theorem unitaryIso_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (x : E ι) :
    ⇑(unitaryIso U x) = (U : Matrix ι ι ℂ) *ᵥ x := rfl

private theorem unitaryIso_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (x : E ι) : unitaryIso (U * V) x = unitaryIso U (unitaryIso V x) := by
  apply (EuclideanSpace.equiv ι ℂ).injective
  change ⇑(unitaryIso (U * V) x) = ⇑(unitaryIso U (unitaryIso V x))
  simp only [unitaryIso_apply, Submonoid.coe_mul, mulVec_mulVec]

private theorem continuous_unitaryIso {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (fun p : Matrix.unitaryGroup ι ℂ × E ι => unitaryIso p.1 p.2) := by
  apply (EuclideanSpace.equiv ι ℂ).symm.continuous.comp
  change Continuous (fun p : Matrix.unitaryGroup ι ℂ × E ι => ⇑(unitaryIso p.1 p.2))
  simp only [unitaryIso_apply]
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((EuclideanSpace.equiv ι ℂ).continuous.comp continuous_snd)

private def haarAxis {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) : E (Fin (Fintype.card ι)) :=
  EuclideanSpace.single (⟨0, h⟩ : Fin (Fintype.card ι)) 1

private def haarCoordinate (ι : Type) [Fintype ι] : E ι ≃ₗᵢ[ℂ] E (Fin (Fintype.card ι)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin ι)

private def haarDirection {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι)
    (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : E ι :=
  (haarCoordinate ι).symm (unitaryIso U (haarAxis h))

private theorem haarDirection_norm {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι)
    (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : ‖haarDirection h U‖ = 1 := by
  simp [haarDirection, haarAxis]

private theorem haarDirection_map {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) :
    unifPure ι = (haar (Fintype.card ι)).map fun U => ⇑(haarDirection h U) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U
  change _ = ⇑((haarCoordinate ι).symm (unitaryIso U (haarAxis h)))
  rw [haarCoordinate, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

private theorem haar_angular_average {ι : Type} [Fintype ι]
    (h : 0 < Fintype.card ι) (f : E ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : E ι, f x) = ∫⁻ U, (∫⁻ x : E ι, f (‖x‖ • haarDirection h U)) ∂haar (Fintype.card ι) := by
  let μ := haar (Fintype.card ι)
  have : μ.IsHaarMeasure := by dsimp [μ, haar]; infer_instance
  have : μ.IsMulRightInvariant := by
    constructor
    intro g
    have : IsProbabilityMeasure (μ.map (· * g)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  let e := haarCoordinate ι
  let T (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : E ι ≃ₗᵢ[ℂ] E ι :=
    e.trans ((unitaryIso U).trans e.symm)
  have hmp U : MeasurePreserving (T U) (volume : Measure (E ι)) volume := by
    let Q : E ι ≃ₗᵢ[ℝ] E ι :=
      { toLinearEquiv := (T U).toLinearEquiv.restrictScalars ℝ, norm_map' := (T U).norm_map }
    exact Q.measurePreserving
  have hmeas : Measurable fun p : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ × E ι => f (T p.1 p.2) := by
    apply hf.comp (e.symm.continuous.comp (continuous_unitaryIso.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))).measurable
  calc
    _ = ∫⁻ U, (∫⁻ x : E ι, f (T U x)) ∂haar (Fintype.card ι) := by
      simp_rw [(fun U => (hmp U).lintegral_comp hf)]
      simp
    _ = ∫⁻ x : E ι, ∫⁻ U, f (T U x) ∂haar (Fintype.card ι) :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ x : E ι, ∫⁻ U, f (‖x‖ • haarDirection h U) ∂haar (Fintype.card ι) := by
      apply lintegral_congr
      intro x
      by_cases hx : x = 0
      · simp [hx]
      let y : E (Fin (Fintype.card ι)) := ‖x‖⁻¹ • e x
      have hnorm : ‖y‖ = 1 := by
        rw [norm_smul, e.norm_map, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      obtain ⟨V, hV⟩ := unitary_column_exists (⟨0, h⟩ : Fin (Fintype.card ι)) y hnorm
      have hV' : unitaryIso V (haarAxis h) = y := by
        apply (EuclideanSpace.equiv _ ℂ).injective
        exact hV
      have hy : e x = ‖x‖ • y := by
        dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      have hf' : Measurable (fun U => f (‖x‖ • haarDirection h U)) := by
        apply hf.comp
        exact ((e.symm.continuous.comp (continuous_unitaryIso.comp
          (continuous_id.prodMk (continuous_const (y := haarAxis h))))).const_smul ‖x‖).measurable
      change (∫⁻ U, f (T U x) ∂μ) = ∫⁻ U, f (‖x‖ • haarDirection h U) ∂μ
      rw [← (measurePreserving_mul_right μ V).lintegral_comp hf']
      apply lintegral_congr
      intro U
      congr 1
      change e.symm (unitaryIso U (e x)) = ‖x‖ • e.symm (unitaryIso (U * V) (haarAxis h))
      rw [hy, unitaryIso_mul, hV']
      -- Both complex-linear isometries are real-linear as well.
      simp only [← Complex.coe_smul, map_smul]
    _ = _ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      apply hf.comp
      exact (continuous_norm.comp continuous_fst |>.smul
        (e.symm.continuous.comp (continuous_unitaryIso.comp
          (continuous_snd.prodMk (continuous_const (y := haarAxis h)))))).measurable



private def radial {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) (x : E ι) : ℝ :=
  ‖x‖ ^ (2 * n) * Real.exp (-(b * ‖x‖ ^ 2))

private theorem radial_nonneg {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) (x : E ι) :
    0 ≤ radial n b x := by unfold radial; positivity

private theorem radial_continuous {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) :
    Continuous (radial (ι := ι) n b) := by unfold radial; fun_prop

private theorem radial_scale {ι : Type} [Fintype ι] (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : E ι, ENNReal.ofReal (radial n b x) =
      ENNReal.ofReal ((b ^ (n + Fintype.card ι))⁻¹) * ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
  let L (c : ℝ) : ℝ≥0∞ := ∫⁻ x : E ι, ENNReal.ofReal (radial n c x)
  change L b = _ * L 1
  let r := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr hb
  have hr2 : r ^ 2 = b := Real.sq_sqrt hb.le
  have hdim : Module.finrank ℝ (E ι) = 2 * Fintype.card ι := by
    simpa using (Module.finrank_mul_finrank ℝ ℂ (E ι)).symm
  have hmap := Measure.map_addHaar_smul (volume : Measure (E ι)) hr.ne'
  rw [hdim, pow_mul, hr2, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _))] at hmap
  have hf : Measurable (fun x : E ι => ENNReal.ofReal (radial n 1 x)) := (radial_continuous _ _).measurable.ennreal_ofReal
  have hsmul : Measurable (fun x : E ι => r • x) := by fun_prop
  have hkey : ENNReal.ofReal (b ^ n) * L b = ENNReal.ofReal ((b ^ Fintype.card ι)⁻¹) * L 1 := by
    calc
      _ = ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 (r • x)) := by
        rw [← lintegral_const_mul _ ((radial_continuous n b).measurable.ennreal_ofReal : Measurable (fun x : E ι => ENNReal.ofReal (radial n b x)))]
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold radial
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, pow_mul r, hr2, mul_pow, hr2, one_mul, mul_assoc]
      _ = ∫⁻ x, ENNReal.ofReal (radial n 1 x) ∂(volume : Measure (E ι)).map (r • ·) :=
        (lintegral_map hf hsmul).symm
      _ = _ := by rw [hmap, lintegral_smul_measure]; rfl
  have hpow : 0 < b ^ n := pow_pos hb _
  calc
    L b = ENNReal.ofReal ((b ^ n)⁻¹) * (ENNReal.ofReal (b ^ n) * L b) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpow.ne', ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [hkey, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_add]

private theorem radial_integrable {ι : Type} [Fintype ι] (n : ℕ) :
    Integrable (radial (ι := ι) n 1) := by
  have hG := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E ι) (b := (1 / 2 : ℝ)) (by norm_num) 0 0
  have hR : Integrable (fun x : E ι => Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
    simpa [mul_zero, zero_mul, add_zero, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re] using hG.norm
  apply (hR.const_mul (2 ^ n * n.factorial : ℝ)).mono' (radial_continuous _ _).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (radial_nonneg _ _ _)]
  have h := Real.pow_div_factorial_le_exp (x := ‖x‖ ^ 2 / 2) (by positivity) n
  have hsmall : ‖x‖ ^ (2 * n) ≤ (2 ^ n * n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 2) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n * n.factorial)] at h
    rwa [pow_mul, mul_comm]
  unfold radial
  calc
    _ ≤ ((2 ^ n * n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 2)) * Real.exp (-(1 * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring



private def qform {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : E ι) : ℝ :=
  expect A x
private def overlap {ι : Type} [Fintype ι] (n : ℕ) (u x : E ι) : ℝ :=
  ‖inner ℂ x u‖ ^ (2*n)
private def gaussianWeight {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u x : E ι) : ℝ :=
  overlap n u x * Real.exp (-(qform A x))
private def gaussianIntegral {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u : E ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (gaussianWeight n A u x)

private theorem continuous_qform {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    Continuous (qform A) := by
  unfold qform expect
  have h := (EuclideanSpace.equiv ι ℂ).continuous
  exact Complex.continuous_re.comp (h.star.dotProduct (continuous_const.matrix_mulVec h))

private theorem continuous_gaussianWeight {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u : E ι) :
    Continuous (gaussianWeight n A u) := by
  unfold gaussianWeight overlap
  exact ((continuous_id.inner continuous_const).norm.pow _).mul (Real.continuous_exp.comp (continuous_qform A).neg)

private theorem qform_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (r : ℝ) (x : E ι) :
    qform A (r • x) = r ^ 2 * qform A x := by
  unfold qform expect
  change (star (r • x.ofLp) ⬝ᵥ (A *ᵥ (r • x.ofLp))).re = _
  rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_smul]
  rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem overlap_smul_left {ι : Type} [Fintype ι] (n : ℕ) (u x : E ι) {r : ℝ} (hr : 0 ≤ r) :
    overlap n u (r • x) = r ^ (2*n) * overlap n u x := by
  unfold overlap
  rw [← Complex.coe_smul, inner_smul_left]
  change ‖conj (r : ℂ) * inner ℂ x u‖ ^ (2*n) = _
  rw [Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

private theorem qform_one {ι : Type} [Fintype ι] [DecidableEq ι] (x : E ι) :
    qform 1 x = ‖x‖ ^ 2 := by
  unfold qform expect
  rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem gaussian_change {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (hdet : B.det ≠ 0) (u : E ι) :
    gaussianIntegral n (B * B) u =
      (ENNReal.ofReal (‖B.det‖ ^ 2))⁻¹ * gaussianIntegral n 1 (B⁻¹.toEuclideanLin u) := by
  let T := B.toEuclideanLin
  let S := B⁻¹.toEuclideanLin
  have hdet' : LinearMap.det T = B.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis]
    simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hreal : LinearMap.det (T.restrictScalars ℝ) = ‖B.det‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars, hdet', Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  have hr : 0 < ‖B.det‖ ^ 2 := pow_pos (norm_pos_iff.mpr hdet) _
  have hvol := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E ι))
    (f := T.restrictScalars ℝ) (hreal ▸ hr.ne')
  rw [hreal, abs_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr] at hvol
  have hq x : qform (B * B) x = ‖T x‖ ^ 2 := by
    rw [← qform_one (T x)]
    unfold qform expect
    rw [one_mulVec]
    change (star x.ofLp ⬝ᵥ (B * B) *ᵥ x).re = (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re
    rw [star_mulVec, hB.eq, ← dotProduct_mulVec, mulVec_mulVec]
  have hi x : inner ℂ (T x) (S u) = inner ℂ x u := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change B⁻¹ *ᵥ u ⬝ᵥ star (B *ᵥ x) = _
    rw [star_mulVec, hB.eq, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, dotProduct_comm]
  have hf := (continuous_gaussianWeight n (1 : Matrix ι ι ℂ) (S u)).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) (T x)) := by
      apply lintegral_congr
      intro x
      simp [gaussianWeight, overlap, hi, hq, qform_one]
    _ = ∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) x) ∂(volume : Measure (E ι)).map T :=
      (lintegral_map hf T.continuous_of_finiteDimensional.measurable).symm
    _ = _ := by
      change (∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) x) ∂(volume : Measure (E ι)).map (T.restrictScalars ℝ)) = _
      rw [hvol, lintegral_smul_measure]
      rfl


private theorem continuous_haarDirection {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) :
    Continuous (haarDirection h) := by
  unfold haarDirection
  apply (haarCoordinate ι).symm.continuous.comp
  apply (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℂ).symm.continuous.comp
  change Continuous (fun U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ =>
    ⇑(unitaryIso U (haarAxis h)))
  simp only [unitaryIso_apply]
  exact continuous_subtype_val.matrix_mulVec continuous_const

set_option maxHeartbeats 500000 in
private theorem gaussian_angular {ι : Type} [Fintype ι] (hι : 0 < Fintype.card ι) (n : ℕ)
    (A : Matrix ι ι ℂ) (u : E ι) (hA : ∀ U, 0 < qform A (haarDirection hι U)) :
    gaussianIntegral n A u =
      (∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hι U) *
        ((qform A (haarDirection hι U)) ^ (n + Fintype.card ι))⁻¹) ∂haar (Fintype.card ι)) *
      ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
  unfold gaussianIntegral
  rw [haar_angular_average hι _ (continuous_gaussianWeight n A u).measurable.ennreal_ofReal]
  have H U : (∫⁻ x : E ι, ENNReal.ofReal (gaussianWeight n A u (‖x‖ • haarDirection hι U))) =
      ENNReal.ofReal (overlap n u (haarDirection hι U) *
        ((qform A (haarDirection hι U)) ^ (n + Fintype.card ι))⁻¹) *
      ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
    let v := haarDirection hι U
    let a := qform A v
    have hnon : 0 ≤ overlap n u v := by unfold overlap; positivity
    calc
      _ = ∫⁻ x : E ι, ENNReal.ofReal (overlap n u v) * ENNReal.ofReal (radial n a x) := by
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_mul hnon]
        congr 1
        unfold gaussianWeight radial
        rw [qform_smul, overlap_smul_left n u v (norm_nonneg _)]
        change ‖x‖ ^ (2 * n) * overlap n u v * Real.exp (-(‖x‖ ^ 2 * a)) = _
        rw [mul_comm (‖x‖ ^ 2) a, mul_assoc, mul_left_comm (‖x‖ ^ (2 * n))]
      _ = _ := by
        rw [lintegral_const_mul _ (radial_continuous n a).measurable.ennreal_ofReal,
          radial_scale n (hA U), ← mul_assoc, ← ENNReal.ofReal_mul hnon]
  simp_rw [H]
  apply lintegral_mul_const
  apply Measurable.ennreal_ofReal
  have hc := continuous_haarDirection hι
  have ha : Measurable (fun U => qform A (haarDirection hι U)) :=
    (continuous_qform A).measurable.comp hc.measurable
  have ho : Measurable (fun U => overlap n u (haarDirection hι U)) := by
    unfold overlap
    exact ((hc.inner continuous_const).norm.pow _).measurable
  exact ho.mul (ha.pow_const _).inv


open scoped Matrix.Norms.L2Operator in
private theorem resolvent_sqrt {D : ℕ} (hD : 0 < D) (O : Matrix (Fin D) (Fin D) ℂ)
    (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (s : ℝ) (hs : |s| < 1) :
    ∃ B : Matrix (Fin D) (Fin D) ℂ,
      B.IsHermitian ∧ B.det ≠ 0 ∧ B * B = 1 - (s : ℂ) • O := by
  let _ : NeZero D := ⟨hD.ne'⟩
  let l := hO.isHermitian.eigenvalues
  let S := Unitary.conjStarAlgAut ℂ _ hO.isHermitian.eigenvectorUnitary
  let a (i : Fin D) := 1 - s * l i
  have ha i : 0 < a i := by
    have hmem : (l i : ℂ) ∈ spectrum ℂ O := by
      rw [hO.isHermitian.spectrum_eq_image_range]
      exact ⟨l i, ⟨i, rfl⟩, rfl⟩
    have hnorm := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hO.eigenvalues_nonneg i)] at hnorm
    have hupper := hnorm.trans hOn
    have habs : |s * l i| ≤ |s| := by
      rw [abs_mul, abs_of_nonneg (hO.eigenvalues_nonneg i)]
      exact mul_le_of_le_one_right (abs_nonneg _) hupper
    dsimp [a]
    linarith [le_abs_self (s * l i)]
  let b (i : Fin D) : ℂ := (Real.sqrt (a i) : ℝ)
  let B := S (diagonal b)
  have hB : B.IsHermitian := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    change star (S (diagonal b)) = S (diagonal b)
    rw [← map_star]
    congr 1
    change (diagonal b)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hb i : b i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha i)).ne'
  have hdet : B.det ≠ 0 := by
    dsimp [B, S]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← Unitary.coe_star]
    have hU (U : Matrix.unitaryGroup (Fin D) ℂ) : (U : Matrix (Fin D) (Fin D) ℂ).det ≠ 0 := by
      have h := congrArg Matrix.det (Unitary.coe_star_mul_self U)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact (mul_ne_zero_iff.mp (h ▸ one_ne_zero)).2
    exact mul_ne_zero (mul_ne_zero (hU _) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)) (hU _)
  refine ⟨B, hB, hdet, ?_⟩
  have hO' : O = S (diagonal fun i => (l i : ℂ)) := hO.isHermitian.spectral_theorem
  change S (diagonal b) * S (diagonal b) = _
  rw [hO', ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one S, ← map_smul S, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, b]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i).le]
    simp [a]
  · simp [hij, Matrix.smul_apply]

private theorem sq_qform {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (x : E ι) : qform (B * B) x = ‖B.toEuclideanLin x‖ ^ 2 := by
  rw [← qform_one (B.toEuclideanLin x)]
  unfold qform expect
  rw [one_mulVec]
  change (star x.ofLp ⬝ᵥ (B * B) *ᵥ x).re = (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re
  rw [star_mulVec, hB.eq, ← dotProduct_mulVec, mulVec_mulVec]

private theorem sq_det_re {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) : (B * B).det.re = ‖B.det‖ ^ 2 := by
  have h : (B * B).det = B.det * conj B.det := by
    change _ = B.det * star B.det
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hB.eq]
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem sq_inv {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hdet : B.det ≠ 0) : (B * B)⁻¹ = B⁻¹ * B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹ B⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

private theorem qform_sub_smul {ι : Type} [Fintype ι] [DecidableEq ι] {O : Matrix ι ι ℂ}
    (s : ℝ) (x : E ι) : qform (1 - (s : ℂ) • O) x = ‖x‖ ^ 2 - s * qform O x := by
  unfold qform expect
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re]
  change qform 1 x - ((s : ℂ) * (star x.ofLp ⬝ᵥ O *ᵥ x)).re = _
  rw [qform_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem expect_eq_rtr_pure {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    expect A u = rtr (A * MixedCloning.Optimal.pure u) := by
  unfold expect rtr Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, MixedCloning.Optimal.pure, Matrix.mulVec, Pi.star_apply,
    Complex.star_def, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]


private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]






private theorem hayashi_probability {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (hu : IsUnitVec u) :
    IsProbabilityMeasure (hayashiLaw n u) := by
  let μ := unifPure (Fin D)
  let a := Fin D
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  have hInt : Integrable W μ := by
    rw [show μ = (haar (Fintype.card a)).map (firstColumn hd) from unifPure_eq_map_firstColumn hd]
    apply (integrable_map_measure hW.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr
    exact (hW.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hMoment := transportHaarMoments @HKOT23.BHH.local_haar_moments hd n
  have h := moment_overlap n u hu (fun i j => (hMoment i j).1) (fun i j => (hMoment i j).2)
  have hmean : (∫ v, (W v : ℂ) ∂μ) = 1 := by
    simp only [W, hayashiWeight, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [integral_const_mul, h, ← mul_assoc]
    exact weight_normalizer hd
  have hmeanReal : (∫ v, W v ∂μ) = 1 := by
    rw [integral_complex_ofReal] at hmean
    exact_mod_cast hmean
  constructor
  unfold hayashiLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ v, ENNReal.ofReal (W v) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnon), hmeanReal, ENNReal.ofReal_one]

private theorem overlap_eq {D : ℕ} (n : ℕ) (u v : E (Fin D)) :
    overlap n u v = ‖star v.ofLp ⬝ᵥ u.ofLp‖ ^ (2 * n) := by
  unfold overlap
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem angular_mass {D n : ℕ} (hD : 0 < D) (u : E (Fin D)) (hu : ‖u‖ = 1)
    (hc : 0 < Fintype.card (Fin D)) :
    ENNReal.ofReal (symDimension D n : ℝ) *
      (∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hc U)) ∂haar (Fintype.card (Fin D))) = 1 := by
  have hu' : IsUnitVec u.ofLp := by
    unfold IsUnitVec
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hprob := hayashi_probability (n := n) hD u.ofLp hu'
  have hmass := hprob.measure_univ
  unfold hayashiLaw at hmass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, haarDirection_map hc] at hmass
  have hfun : Measurable (fun v => ENNReal.ofReal (hayashiWeight n u.ofLp v)) :=
    (continuous_hayashiWeight n continuous_const continuous_id).measurable.ennreal_ofReal
  have hdir : Measurable (fun U => (haarDirection hc U).ofLp) :=
    ((EuclideanSpace.equiv _ ℂ).continuous.comp (continuous_haarDirection hc)).measurable
  rw [lintegral_map hfun hdir] at hmass
  have h (U : Matrix.unitaryGroup (Fin (Fintype.card (Fin D))) ℂ) :
      ENNReal.ofReal (hayashiWeight n u.ofLp (haarDirection hc U).ofLp) =
        ENNReal.ofReal (symDimension D n : ℝ) * ENNReal.ofReal (overlap n u (haarDirection hc U)) := by
    rw [overlap_eq, ← ENNReal.ofReal_mul (by positivity)]
    simp [hayashiWeight]
  simp_rw [h] at hmass
  rw [lintegral_const_mul] at hmass
  · exact hmass
  · unfold overlap
    exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.ennreal_ofReal)

private theorem gaussian_isotropic {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (w : E (Fin D)) :
    ENNReal.ofReal (symDimension D n : ℝ) * gaussianIntegral n 1 w =
      ENNReal.ofReal (‖w‖ ^ (2 * n)) * (∫⁻ x : E (Fin D), ENNReal.ofReal (radial n 1 x)) := by
  have hc : 0 < Fintype.card (Fin D) := by simpa using hD
  have ha U : 0 < qform 1 (haarDirection hc U) := by rw [qform_one, haarDirection_norm]; norm_num
  rw [gaussian_angular hc n 1 w ha]
  simp only [qform_one, haarDirection_norm, one_pow, inv_one, mul_one]
  rw [← mul_assoc]
  congr 1
  by_cases hw : w = 0
  · subst w
    simp [overlap, (show 2 * n ≠ 0 by omega)]
  let u : E (Fin D) := ‖w‖⁻¹ • w
  have hnw := norm_ne_zero_iff.mpr hw
  have hnw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnw]
  have heq : w = ‖w‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
  have heq' (x : E (Fin D)) : overlap n w x = ‖w‖ ^ (2 * n) * overlap n u x := by
    conv_lhs => rw [heq]
    unfold overlap
    rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  simp_rw [heq', ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  rw [lintegral_const_mul, mul_left_comm, angular_mass hD u hu hc, mul_one]
  unfold overlap
  exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.ennreal_ofReal)

private theorem zlaplace_angular {D n : ℕ} (hD : 0 < D) (hn : 0 < n)
    (O : Matrix (Fin D) (Fin D) ℂ) (u : E (Fin D)) (hu : IsUnitVec u.ofLp) (t : ℝ)
    (hc : 0 < Fintype.card (Fin D))
    (hA : ∀ U, 0 < qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) (haarDirection hc U)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂zLaw D n O u.ofLp) =
      ENNReal.ofReal (symDimension D n : ℝ) *
        ∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hc U) *
          ((qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) (haarDirection hc U)) ^
            (n + Fintype.card (Fin D)))⁻¹) ∂haar (Fintype.card (Fin D)) := by
  let m := n + D
  let r : ℝ := n + D
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : (m : ℝ) = r := by simp [m, r]
  have hr : 0 < r := hmr ▸ Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let γ := gammaMeasure r r
  let μ := hayashiLaw n u.ofLp
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hr hr
  have : IsProbabilityMeasure μ := hayashi_probability hD u.ofLp hu
  let Y (v : Fin D → ℂ) := (r / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Measurable Y := by
    unfold Y
    apply Measurable.const_mul
    apply Complex.continuous_re.measurable.comp
    exact (continuous_const.matrix_mul (continuous_matrix fun i j => by
      simp only [MixedCloning.Optimal.pure]; fun_prop)).matrix_trace.measurable
  have hprod : γ.prod (μ.map Y) = (γ.prod μ).map (Prod.map id Y) :=
    (by simpa using (Measure.map_prod_map γ μ measurable_id hY))
  let F (p : ℝ × (Fin D → ℂ)) := ENNReal.ofReal (Real.exp (t * (p.1 * Y p.2)))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (t * z))) := by fun_prop
  change (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂(γ.prod (μ.map Y)).map (fun p => p.1 * p.2)) = _
  rw [lintegral_map he (by fun_prop), hprod, lintegral_map (by fun_prop) (measurable_id.prodMap hY)]
  change (∫⁻ p, F p ∂γ.prod μ) = _
  rw [lintegral_prod_symm' F hF]
  have hL : Measurable (fun v => ∫⁻ x, F (x, v) ∂γ) := hF.lintegral_prod_left'
  have hW : Measurable (fun v => ENNReal.ofReal (hayashiWeight n u.ofLp v)) :=
    (continuous_hayashiWeight n continuous_const continuous_id).measurable.ennreal_ofReal
  change (∫⁻ v, (∫⁻ x, F (x,v) ∂γ) ∂(unifPure (Fin D)).withDensity _) = _
  have hdir : Measurable (fun U => (haarDirection hc U).ofLp) :=
    ((EuclideanSpace.equiv _ ℂ).continuous.comp (continuous_haarDirection hc)).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hL, haarDirection_map hc]
  rw [lintegral_map (hW.mul hL) hdir]
  rw [← lintegral_const_mul]
  · apply lintegral_congr
    intro U
    let v := haarDirection hc U
    let b := (t * Y v.ofLp)
    let a := qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) v
    have hq : r * a = r - b := by
      unfold a b Y
      rw [qform_sub_smul, haarDirection_norm, qform, expect_eq_rtr_pure]
      ring
    have hb : b < r := by linarith [mul_pos hr (hA U)]
    have harr : r / (r - b) = a⁻¹ := by
      rw [← hq, div_mul_eq_div_div, div_self hr.ne', one_div]
    change ENNReal.ofReal (hayashiWeight n u.ofLp v.ofLp) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * (x * Y v.ofLp))) ∂γ) = _
    simp_rw [show ∀ x : ℝ, t * (x * Y v.ofLp) = b * x by intro x; dsimp [b]; ring]
    change (ENNReal.ofReal (hayashiWeight n u.ofLp v.ofLp) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (b * x)) ∂gammaMeasure r r)) = _
    rw [← hmr, gamma_laplace m m b hm (hmr.symm ▸ hr) (hmr.symm ▸ hb), hmr, harr, inv_pow, Fintype.card_fin,
      ← ENNReal.ofReal_mul (show 0 ≤ hayashiWeight n u.ofLp v.ofLp by unfold hayashiWeight; positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (symDimension D n))]
    congr 1
    rw [overlap_eq, hayashiWeight, Fintype.card_fin, mul_assoc]
  · refine Measurable.ennreal_ofReal ?_
    have ha := (continuous_qform (1 - ((t / (n : ℝ) : ℝ) : ℂ) • O)).comp (continuous_haarDirection hc)
    unfold overlap
    exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.mul
      ((ha.measurable.pow_const _).inv))

end SpecBeyondKW

open SpecBeyondKW

set_option maxHeartbeats 900000 in
theorem solution (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun z : ℝ => Real.exp (t * z)) (zLaw D n O u) ∧
      ∫ z, Real.exp (t * z) ∂(zLaw D n O u) =
        ((1 - ((t / n : ℝ) : ℂ) • O).det.re)⁻¹ *
          ((star u ⬝ᵥ ((1 - ((t / n : ℝ) : ℂ) • O)⁻¹ *ᵥ u)).re) ^ n := by
  let v : E (Fin D) := (EuclideanSpace.equiv (Fin D) ℂ).symm u
  let s : ℝ := t / n
  have hv : IsUnitVec v.ofLp := hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : |s| < 1 := by
    rw [show s = t / (n : ℝ) from rfl, abs_div, abs_of_pos hn', div_lt_one hn']
    exact ht
  let A := 1 - (s : ℂ) • O
  obtain ⟨B, hB, hdet, hBA⟩ := resolvent_sqrt hD O hO hOn s hs
  change B * B = A at hBA
  let w := B⁻¹.toEuclideanLin v
  have hdet' : 0 < A.det.re := by
    rw [← hBA, sq_det_re hB]
    exact pow_pos (norm_pos_iff.mpr hdet) _
  have hq : qform A⁻¹ v = ‖w‖ ^ 2 := by
    rw [← hBA, sq_inv hdet, sq_qform hB.inv]
  have hc : 0 < Fintype.card (Fin D) := by simpa using hD
  have hA U : 0 < qform A (haarDirection hc U) := by
    rw [← hBA, sq_qform hB]
    apply pow_pos (norm_pos_iff.mpr _) _
    intro hz
    have hz' : B *ᵥ (haarDirection hc U).ofLp = 0 := congrArg WithLp.ofLp hz
    have hinv := congrArg (B⁻¹ *ᵥ ·) hz'
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, mulVec_zero] at hinv
    have : haarDirection hc U = 0 := (EuclideanSpace.equiv (Fin D) ℂ).injective hinv
    have := haarDirection_norm hc U
    rw [‹haarDirection hc U = 0›, norm_zero] at this
    exact zero_ne_one this
  let C := ∫⁻ x : E (Fin D), ENNReal.ofReal (radial n 1 x)
  have hCfin : C ≠ ∞ := by
    have hi := (radial_integrable (ι := Fin D) n).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (radial_nonneg n 1))] at hi
    exact hi.ne
  have hCpos : C ≠ 0 := by
    obtain ⟨U⟩ : Nonempty (Matrix.unitaryGroup (Fin (Fintype.card (Fin D))) ℂ) := ⟨1⟩
    have hpos := integral_pos_of_integrable_nonneg_nonzero
      (x := haarDirection hc U) (radial_continuous n 1) (radial_integrable n) (radial_nonneg n 1)
      (by unfold radial; rw [haarDirection_norm]; positivity)
    have hL := ofReal_integral_eq_lintegral_ofReal (radial_integrable (ι := Fin D) n)
      (ae_of_all _ (radial_nonneg n 1))
    exact (hL ▸ ENNReal.ofReal_pos.mpr hpos).ne'
  let L := ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂zLaw D n O u
  have hlap : L * C = ENNReal.ofReal (symDimension D n : ℝ) * gaussianIntegral n A v := by
    rw [gaussian_angular hc n A v hA, ← mul_assoc]
    congr 1
    exact zlaplace_angular hD hn O v hv t hc hA
  have hL : L = ENNReal.ofReal ((A.det.re)⁻¹ * (qform A⁻¹ v) ^ n) := by
    apply (ENNReal.mul_left_inj hCpos hCfin).mp
    have hJ : gaussianIntegral n A v =
        (ENNReal.ofReal (‖B.det‖ ^ 2))⁻¹ * gaussianIntegral n 1 w :=
      hBA ▸ gaussian_change n B hB hdet v
    have hdetA : A.det.re = ‖B.det‖ ^ 2 := hBA ▸ sq_det_re hB
    rw [hlap, hJ, mul_left_comm, gaussian_isotropic hD hn w, ← mul_assoc, hdetA]
    change _ = ENNReal.ofReal ((‖B.det‖ ^ 2)⁻¹ * qform A⁻¹ v ^ n) * C
    rw [pow_mul ‖w‖ 2 n, ← hq, ← ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.mpr hdet) _),
      ← ENNReal.ofReal_mul (by positivity)]
  have hint : Integrable (fun z : ℝ => Real.exp (t * z)) (zLaw D n O u) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    change L < ∞
    rw [hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hreal := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos (t * z)).le)
    hint.aestronglyMeasurable
  change (∫ z, Real.exp (t * z) ∂zLaw D n O u) = (A.det.re)⁻¹ * (qform A⁻¹ v) ^ n
  rw [hreal, show (∫⁻ a, ENNReal.ofReal (Real.exp (t * a)) ∂zLaw D n O u) = L from rfl, hL,
    ENNReal.toReal_ofReal (by rw [hq]; positivity)]
